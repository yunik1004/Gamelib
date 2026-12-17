import Gamelib.Core.Circular
import Gamelib.Core.Threshold.Basic
import Gamelib.Presentation.Feedback.Animation
import Gamelib.Time.Fade.Basic

namespace Gamelib.Animation

/-- A validated sequence with a key at zero and an exclusive end. -/
structure Clip (P : Type) where
  first : P
  rest : Timeline Nat P
  duration : Nat
  positive : 0 < duration
  ordered : ((0 : Nat) :: rest.map Timed.atTime).Pairwise (· < ·)
  inside : ∀ k ∈ rest, k.atTime < duration

variable {P : Type}

private theorem sorted (xs : List Nat)
    (h : (xs.zip (xs.drop 1)).all fun (a,b) => a < b) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change (decide (x < y) && ((y :: ys).zip ys).all fun (a,b) => a < b) = true at h
      obtain ⟨xy,tail⟩ := Bool.and_eq_true_iff.mp h
      have lt := of_decide_eq_true xy
      have p := ih tail
      refine List.pairwise_cons.mpr ⟨?_,p⟩
      intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      exact Nat.lt_trans lt ((List.pairwise_cons.mp p).1 _ m)

/-- Validate once before sampling. Reject empty, unordered and out-of-range keys. -/
def prepare (anim : Animation Nat P) (duration : Nat) : Option (Clip P) :=
  match anim.frames with
  | [] => none
  | ⟨t,p⟩ :: rest =>
    if ok : (Animation.mk (⟨t,p⟩ :: rest)).fits duration (rest.length+1) then
      some ⟨p,rest,duration,by simp [fits] at ok; omega,by
        simp only [fits,List.map_cons,List.head?_cons,Bool.and_eq_true,beq_iff_eq,
          Option.some.injEq] at ok
        have eq : t = 0 := ok.1.1.2
        subst t
        exact sorted _ ok.1.2,by simp [fits] at ok; grind⟩
    else none

theorem prepare_iff (anim : Animation Nat P) (duration : Nat) :
    (anim.prepare duration).isSome ↔ anim.fits duration anim.frames.length := by
  cases anim with
  | mk frames =>
    cases frames with
    | nil => simp [prepare,fits]
    | cons k ks =>
      cases k
      unfold prepare
      dsimp only
      split <;> simp_all

private def interpolate (mix : P → P → Rat → P) (t : Nat) (a : Timed Nat P) :
    Timeline Nat P → P
  | [] => a.event
  | b :: bs =>
    if t < b.atTime then
      if t = a.atTime then a.event
      else mix a.event b.event (((t-a.atTime : Nat) : Rat) / (b.atTime-a.atTime : Nat))
    else interpolate mix t b bs

/-- Sample a local tick. Hold the final key until the exclusive end. -/
def Clip.sample (c : Clip P) (mix : P → P → Rat → P) (t : Fin c.duration) :=
  interpolate mix t.val ⟨0,c.first⟩ c.rest

private theorem atKey (mix : P → P → Rat → P) (a k : Timed Nat P) (ks : Timeline Nat P)
    (order : (a.atTime :: ks.map Timed.atTime).Pairwise (· < ·)) (m : k ∈ a :: ks) :
    interpolate mix k.atTime a ks = k.event := by
  induction ks generalizing a with
  | nil => simp at m; subst k; rfl
  | cons b bs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    have ab := before b.atTime (by simp)
    rcases List.mem_cons.mp m with rfl | m
    · simp [interpolate,ab]
    have le : b.atTime ≤ k.atTime := by
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_refl _
      exact Nat.le_of_lt ((List.pairwise_cons.mp tail).1 _ (List.mem_map_of_mem m))
    rw [interpolate,ite_eq_right (by omega)]
    exact ih b tail m

theorem Clip.sample_key (c : Clip P) (mix : P → P → Rat → P) (k : Timed Nat P)
    (m : k ∈ ⟨0,c.first⟩ :: c.rest) (h : k.atTime < c.duration) :
    c.sample mix ⟨k.atTime,h⟩ = k.event :=
  atKey mix _ k _ c.ordered m

/-- Reusable array of keys for random access to a validated clip. -/
structure Clip.Index (P : Type) where
  private mk ::
  duration : Nat
  private first : Timed Nat P
  private keys : Array (Timed Nat P)

/-- Build once per clip, independently of the interpolation function. -/
def Clip.index (c : Clip P) : Clip.Index P :=
  ⟨c.duration,⟨0,c.first⟩,(⟨0,c.first⟩ :: c.rest).toArray⟩

/-- Find the first later key by binary search, then interpolate its segment. -/
def Clip.Index.sample (idx : Clip.Index P) (mix : P → P → Rat → P) (t : Fin idx.duration) :=
  let i := Threshold.least (fun n => idx.keys[n+1]?.all (t.val < ·.atTime)) (idx.keys.size-1)
  interpolate mix t.val (idx.keys[i]?.getD idx.first) idx.keys[i+1]?.toList

private theorem interpolate_segment (mix : P → P → Rat → P) (t : Nat)
    (a fallback : Timed Nat P) (ks : Timeline Nat P) (i : Nat)
    (stop : ks[i]?.all (t < ·.atTime))
    (least : ∀ n, ks[n]?.all (t < ·.atTime) → i ≤ n) :
    interpolate mix t ((a :: ks)[i]?.getD fallback) ks[i]?.toList =
      interpolate mix t a ks := by
  induction ks generalizing a i with
  | nil =>
    have := least 0 (by simp)
    have eq : i = 0 := by omega
    subst i
    rfl
  | cons b bs ih =>
    cases i with
    | zero =>
      have lt : t < b.atTime := by simpa using stop
      simp [interpolate,lt]
    | succ k =>
      have after : ¬t < b.atTime := by
        intro lt
        have := least 0 (by simp [lt])
        omega
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih b k stop
        (fun n h => Nat.le_of_succ_le_succ (least (n+1) h))]
      rw [interpolate.eq_2,ite_eq_right after]

theorem Clip.index_sample (c : Clip P) (mix : P → P → Rat → P) (t : Fin c.duration) :
    c.index.sample mix t = c.sample mix t := by
  let test := fun (n : Nat) => c.rest[n]?.all (t.val < ·.atTime)
  have mono : ∀ {i j}, test i → i ≤ j → test j := by
    intro i j yes le
    by_cases inside : j < c.rest.length
    · by_cases eq : i = j
      · exact eq ▸ yes
      have ord := List.pairwise_map.mp (List.pairwise_cons.mp c.ordered).2
      have earlier := List.pairwise_iff_getElem.mp ord i j (by omega) inside (by omega)
      simp [test,List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (show i < c.rest.length by omega)] at yes ⊢
      exact Nat.lt_trans yes earlier
    · simp [test,List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  obtain ⟨stop,least⟩ := Threshold.least_spec test (fun n => test n) (fun _ => Iff.rfl)
    mono c.rest.length (by simp [test])
  simp only [index,Index.sample,List.getElem?_toArray,List.getElem?_cons_succ,
    List.size_toArray,List.length_cons,Nat.add_sub_cancel,sample]
  exact interpolate_segment mix t.val _ _ c.rest _ stop least

inductive Blend where
  | additive
  | override
  deriving Repr, DecidableEq

inductive Sampling where
  | hold
  | linear
  deriving Repr, DecidableEq

variable {J : Type}

/-- A scheduled layer of scalar channels. The cut is an exclusive global tick.
Additive keys are offsets. Override keys are absolute channel values. -/
structure Layer (J : Type) where
  clip : Clip (J → Rat)
  slot : Window
  mode : Blend
  mask : J → Bool := fun _ => true
  looping : Bool := false
  sampling : Sampling := .linear
  fade : Fade := {}
  weight : Rat := 1
  valid : 0 ≤ weight ∧ weight ≤ 1 := by decide +kernel
  cut : Option Nat := none
  /-- Shortest paths for absolute channels. Additive keys remain signed offsets. -/
  circular : J → Option Circular := fun _ => none

namespace Layer

def localTick (l : Layer J) (t : Nat) : Option (Fin l.clip.duration) :=
  if l.slot.active t && l.cut.all (t < ·) then
    let age := t - l.slot.start
    if l.looping then some ⟨age % l.clip.duration,Nat.mod_lt _ l.clip.positive⟩
    else if h : age < l.clip.duration then some ⟨age,h⟩ else none
  else none

theorem localTick_iff (l : Layer J) (t : Nat) :
    (l.localTick t).isSome ↔ l.slot.active t ∧ (∀ stop ∈ l.cut, t < stop) ∧
      (l.looping ∨ t - l.slot.start < l.clip.duration) := by
  unfold localTick
  cases l.cut <;> cases l.looping <;> simp <;> grind

private def difference (l : Layer J) (j : J) (a b : Rat) :=
  match l.mode, l.circular j with
  | .override, some c => c.delta a b
  | _, _ => b - a

/-- Interpolate two poses using the sampling and channel rules of this layer. -/
def mix (l : Layer J) (a b : J → Rat) (r : Rat) (j : J) :=
  match l.sampling with
  | .hold => a j
  | .linear => a j + l.difference j (a j) (b j) * r

private def combine (l : Layer J) (base : J → Rat) (amount : Rat) (pose : J → Rat)
    (j : J) : Rat :=
  if l.mask j then
    match l.mode with
    | .additive => base j + amount * pose j
    | .override => base j + amount * l.difference j (base j) (pose j)
  else base j

/-- Apply the scheduled pose to selected channels. -/
def apply (l : Layer J) (t : Nat) (base : J → Rat) : J → Rat :=
  match l.localTick t with
  | none => base
  | some u => l.combine base (l.fade.gain l.slot t * l.weight) (l.clip.sample l.mix u)

theorem zero_weight (l : Layer J) (t : Nat) (base : J → Rat) (zero : l.weight = 0) :
    l.apply t base = base := by
  funext j
  unfold apply
  cases l.localTick t with
  | none => rfl
  | some u =>
    unfold combine
    cases l.mode <;> simp [zero,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]

theorem circular_override (l : Layer J) (t : Nat) (base : J → Rat) (j : J)
    (c : Circular) (u : Fin l.clip.duration) (time : l.localTick t = some u)
    (mode : l.mode = .override) (selected : l.mask j) (arc : l.circular j = some c)
    (full : l.fade.gain l.slot t * l.weight = 1) :
    c.wrap (l.apply t base j) = c.wrap (l.clip.sample l.mix u j) := by
  simp [apply,combine,time,selected,mode,difference,arc,full,Rat.one_mul,Circular.arrival]

theorem masked (l : Layer J) (t : Nat) (base : J → Rat) (j : J) (off : l.mask j = false) :
    l.apply t base j = base j := by
  unfold apply
  cases l.localTick t <;> simp [combine,off]

theorem stopped (l : Layer J) (t : Nat) (base : J → Rat) {stop : Nat}
    (cut : l.cut = some stop) (past : stop ≤ t) : l.apply t base = base := by
  simp [apply,localTick,cut,Nat.not_lt.mpr past]

theorem before_cut (l : Layer J) (t stop : Nat) (base : J → Rat) (early : t < stop) :
    {l with cut := some stop}.apply t base = {l with cut := none}.apply t base := by
  have eq : {l with cut := some stop}.localTick t = {l with cut := none}.localTick t := by
    simp [localTick,early]
  unfold apply
  rw [eq]
  cases {l with cut := none}.localTick t <;> rfl

end Layer

/-- Draw from the base pose upward. Each layer reads the same global tick. -/
def poseAt (layers : List (Layer J)) (base : J → Rat) (t : Nat) :=
  layers.foldl (fun pose l => l.apply t pose) base

theorem poseAt_append (lower upper : List (Layer J)) (base : J → Rat) (t : Nat) :
    poseAt (lower ++ upper) base t = poseAt upper (poseAt lower base t) t :=
  List.foldl_append

theorem poseAt_masked (layers : List (Layer J)) (base : J → Rat) (t : Nat) (j : J)
    (off : ∀ l ∈ layers, l.mask j = false) : poseAt layers base t j = base j := by
  induction layers generalizing base with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.forall_mem_cons] at off
    exact (ih (l.apply t base) off.2).trans (l.masked t base j off.1)

private structure Track (J : Type) where
  layer : Layer J
  index : Clip.Index (J → Rat)
  same : index.duration = layer.clip.duration

/-- A stack with one key index per layer. -/
structure Playback (J : Type) where
  private mk ::
  private tracks : List (Track J)

def prepareLayers (layers : List (Layer J)) : Playback J :=
  ⟨layers.map fun l => ⟨l,l.clip.index,rfl⟩⟩

-- Materialize the segment and gain once before evaluating individual channels.
private structure Frame (J : Type) where
  layer : Layer J
  amount : Rat
  pose : J → Rat

private def Track.frame (track : Track J) (t : Nat) : Option (Frame J) := do
  let l := track.layer
  let u ← l.localTick t
  return ⟨l,l.fade.gain l.slot t * l.weight,track.index.sample l.mix (Fin.cast track.same.symm u)⟩

/-- A sampled stack sharing the selected segments and gains across channels. -/
structure Pose (J : Type) where
  private mk ::
  private base : J → Rat
  private frames : List (Frame J)

def Playback.poseAt (playback : Playback J) (base : J → Rat) (t : Nat) : Pose J :=
  ⟨base,playback.tracks.filterMap (·.frame t)⟩

def Pose.read (p : Pose J) : J → Rat :=
  p.frames.foldl (fun pose f => f.layer.combine pose f.amount f.pose) p.base

instance : CoeFun (Pose J) (fun _ => J → Rat) := ⟨Pose.read⟩

theorem prepareLayers_poseAt (layers : List (Layer J)) (base : J → Rat) (t : Nat) :
    ((prepareLayers layers).poseAt base t).read = poseAt layers base t := by
  induction layers generalizing base with
  | nil => rfl
  | cons l ls ih =>
    change _ = poseAt ls (l.apply t base) t
    rw [← ih]
    simp only [prepareLayers,Playback.poseAt,Pose.read,List.map_cons,List.filterMap_cons,Track.frame,Layer.apply]
    cases l.localTick t with
    | none => rfl
    | some u =>
      have key (h : l.clip.duration = l.clip.index.duration) :
          l.clip.index.sample l.mix (Fin.cast h u) = l.clip.sample l.mix u :=
        l.clip.index_sample l.mix u
      simp only [Option.bind_eq_bind,Option.bind_some,pure,List.foldl_cons,key]

end Gamelib.Animation
