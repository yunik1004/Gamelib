import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Order
import Gamelib.Time.Order
import Gamelib.Interaction.TapPlan.Basic

/-- The timestamp and key of a press, independent of its source ID. -/
def Gamelib.Press.toTap {K : Type} (p : Gamelib.Press K) : Gamelib.Timed Nat K :=
  ⟨p.tick,p.key⟩

namespace Gamelib.InputCue

variable {K : Type}

/-- Stable time order preserves each down and release pair, including simultaneous taps. -/
theorem sort_tapTrace (xs : Timeline Nat K) :
    (tapTrace xs).mergeSort Timed.noLater = tapTrace (xs.mergeSort Timed.noLater) := by
  unfold tapTrace
  apply Timed.sort_flatMap
  simp

private def indexed (i : Nat) : Timeline Nat K → Timeline Nat (K × Nat)
  | [] => []
  | x :: xs => ⟨x.atTime,x.event,i⟩ :: indexed (i+2) xs

private def expand (x : Timed Nat (K × Nat)) : Timeline Nat (KeyChange K × Nat) :=
  [⟨x.atTime,⟨x.event.1,true⟩,x.event.2⟩,⟨x.atTime,⟨x.event.1,false⟩,x.event.2+1⟩]

private def unpack (x : Timed Nat (KeyChange K × Nat)) : Timed Nat (KeyChange K) × Nat :=
  (⟨x.atTime,x.event.1⟩,x.event.2)

private theorem zip_trace (xs : Timeline Nat K) (i : Nat) :
    (tapTrace xs).zipIdx i = ((indexed i xs).flatMap expand).map unpack := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [tapTrace,List.flatMap_cons,List.cons_append,List.nil_append,List.zipIdx_cons] at *
    rw [ih]
    rfl

private def asPress (x : Timed Nat (K × Nat)) : Press K := ⟨x.event.2,x.event.1,x.atTime⟩

variable [DecidableEq K]

private theorem edges_eq (xs : Timeline Nat K) :
    Press.edges (tapTrace xs) = ((indexed 0 xs).mergeSort Timed.noLater).map asPress := by
  have same : ∀ x : Timed Nat (K × Nat), ∀ y ∈ expand x, y.atTime = x.atTime := by
    simp [expand]
  unfold Press.edges Press.edgesWith TimeOrder.sort
  rw [zip_trace,← List.map_mergeSort (r := Timed.noLater) (by intros; rfl),
    Timed.sort_flatMap expand same]
  generalize (indexed 0 xs).mergeSort Timed.noLater = ys
  rw [← List.nil_append (ys.map asPress)]
  change _ = (#[] : Array (Press K)).toList ++ ys.map asPress
  generalize (#[] : Array (Press K)) = arr
  induction ys generalizing arr with
  | nil => simp
  | cons y ys ih =>
    specialize ih (arr.push (asPress y))
    simp only [Array.toList_push,List.append_assoc,List.singleton_append] at ih
    simpa [expand,unpack,asPress,List.forIn_cons] using ih

omit [DecidableEq K] in
private theorem released (xs : Timeline Nat K) (t : Nat) :
    (((tapTrace xs).takeWhile (·.atTime < t)).getLast?.map (·.event.down)).getD false = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((_ :: _ :: tapTrace xs).takeWhile _).getLast?.map _).getD false = false
    by_cases h : x.atTime < t
    · simp only [List.takeWhile_cons,h,decide_true,↓reduceIte]
      cases eq : (tapTrace xs).takeWhile (·.atTime < t) with
      | nil => rfl
      | cons y ys => rw [eq] at ih; simpa using ih
    simp [h]

private theorem select (xs : Timeline Nat K) (k : K) (t : Nat) :
    ((tapTrace xs).filter fun e => e.event.key == k && e.atTime ≤ t) =
      tapTrace (xs.filter fun x => x.event == k && x.atTime ≤ t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tapTrace,List.flatMap_cons,List.cons_append,List.nil_append,List.filter_cons] at *
    split <;> simp_all

/-- A rest accepts a tap replay exactly when it has ended and excludes every tap on its key. -/
theorem rest_tapTrace_iff (xs : Timeline Nat K) (k : K) (s : Interval Nat) (now : Nat) :
    judgeRest k s (tapTrace xs) now = .hit ↔
      s.last ≤ now ∧ ∀ x ∈ xs, x.event = k → ¬s.contains x.atTime := by
  rw [rest_hit_iff]
  unfold KeyChange.quiet TimeOrder.sort
  simp only [select,← show @Timed.noLater (KeyChange K) =
    (fun a b => decide (a.atTime ≤ b.atTime)) from rfl,sort_tapTrace,released]
  simp [during,tapTrace,List.mem_mergeSort,Interval.contains]
  grind

/-- Last tick needed to observe every target and closed rest in a planned replay. -/
def replayEnd : List (InputCue K) → Nat
  | [] => 0
  | .press p :: cs => max p.target.last (replayEnd cs)
  | .rest _ s :: cs => max s.last (replayEnd cs)

private theorem consume (p : Prompt K) (x : Timed Nat K) (xs : Timeline Nat K)
    (es : List (Press K)) (now : Nat) (key : x.event = p.key)
    (hit : p.target.contains x.atTime) (done : p.target.last ≤ now)
    (priority : ∀ y ∈ xs, y.event = p.key → p.start ≤ y.atTime → x.atTime ≤ y.atTime)
    (trace : es.map Press.toTap = (x :: xs).mergeSort Timed.noLater)
    (unique : (es.map Press.id).Nodup) :
    ∃ e : Press K, es.find? (fun y => y.key == p.key && p.start ≤ y.tick &&
      y.tick ≤ min now p.stop) = some e ∧ p.target.contains e.tick ∧
      (Press.remaining es [e.id]).map Press.toTap = xs.mergeSort Timed.noLater := by
  obtain ⟨l,r,h,tail,lt⟩ := List.mergeSort_cons (le := Timed.noLater (E := K))
    (by simp [Timed.noLater]; intros; omega) (by simp [Timed.noLater]; intros; omega) x xs
  obtain ⟨a,b,rfl,rfl,rest⟩ := List.map_eq_append_iff.mp (trace.trans h)
  obtain ⟨e,c,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest
  have miss : a.find? (fun y =>
      y.key == p.key && p.start ≤ y.tick && y.tick ≤ min now p.stop) = none := by
    rw [List.find?_eq_none]
    intro z m
    have mem := List.mem_map_of_mem (f := Press.toTap) m
    have old : z.toTap ∈ xs := List.mem_mergeSort.mp (by rw [tail]; simp [mem])
    have before : z.tick < e.tick := Nat.lt_of_not_ge fun le => by
      have u := lt _ mem
      change (!decide (e.tick ≤ z.tick)) = true at u
      simp [le] at u
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨⟨same,lo⟩,_⟩
    exact Nat.not_le_of_gt before (priority _ old same (of_decide_eq_true lo))
  refine ⟨e,?_,hit,?_⟩
  · have lo : p.start ≤ e.tick := Nat.le_trans p.begins hit.1
    have last : e.tick ≤ min now p.stop :=
      Nat.le_min.mpr ⟨Nat.le_trans hit.2 done,Nat.le_trans hit.2 p.ends⟩
    change e.key = p.key at key
    simp [List.find?_append,miss,key,lo,last]
  · simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
    have keep (ys : List (Press K)) (free : e.id ∉ ys.map Press.id) :
        ys.filter (fun z => ![e.id].contains z.id) = ys := by
      apply List.filter_eq_self.mpr
      intro z m
      simp
      exact fun eq => free (List.mem_map.mpr ⟨z,m,eq⟩)
    have left : e.id ∉ a.map Press.id := fun m => unique.2.2 _ m _ (by simp) rfl
    rw [Press.remaining,List.filter_append,keep a left,List.filter_cons,keep c unique.2.1.1,tail]
    simp

private theorem hits (cs : List (InputCue K)) (xs : Timeline Nat K) (es : List (Press K))
    (now : Nat) (ok : Matches cs xs) (done : replayEnd cs ≤ now)
    (trace : es.map Press.toTap = xs.mergeSort Timed.noLater)
    (unique : (es.map Press.id).Nodup) :
    let j := Prompt.judgePresses (prompts cs) es now
    (∀ r ∈ j.results, r.1 = .hit) ∧ j.unused = [] := by
  induction cs generalizing es xs with
  | nil =>
    rw [Matches] at ok
    simp [ok] at trace
    subst es
    exact ⟨fun _ m => by contradiction,rfl⟩
  | cons c cs ih =>
    cases c with
    | rest k s => exact ih xs es ok (Nat.le_trans (Nat.le_max_right ..) done) trace unique
    | press p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨key,hit,priority,tail⟩ := ok
        obtain ⟨bound,rest⟩ := Nat.max_le.mp done
        obtain ⟨e,found,valid,remove⟩ := consume p x xs es now key hit bound priority trace unique
        obtain ⟨eq,unused⟩ := Prompt.judgePresses_hit p (prompts cs) es now e found valid
        have next := ih xs _ tail rest remove (unique.sublist (List.filter_sublist.map _))
        change (∀ r ∈ (Prompt.judgePresses (p :: prompts cs) es now).results, r.1 = .hit) ∧ _
        rw [eq]
        exact ⟨List.forall_mem_cons.mpr ⟨rfl,next.1⟩,unused.trans next.2⟩

omit [DecidableEq K] in
private theorem rest_end (cs : List (InputCue K)) (k : K) (s : Interval Nat)
    (m : rest k s ∈ cs) : s.last ≤ replayEnd cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact Nat.le_max_left ..
    cases c <;> exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

omit [DecidableEq K] in
private theorem observed (cs : List (InputCue K)) (xs : Timeline Nat K) (now : Nat)
    (ok : Matches cs xs) (done : replayEnd cs ≤ now) : ∀ x ∈ xs, x.atTime ≤ now := by
  induction cs generalizing xs with
  | nil => rw [Matches] at ok; simp [ok]
  | cons c cs ih =>
    cases c with
    | rest => exact ih _ ok (Nat.le_trans (Nat.le_max_right ..) done)
    | press p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨_,hit,_,tail⟩ := ok
        obtain ⟨bound,rest⟩ := Nat.max_le.mp done
        exact List.forall_mem_cons.mpr ⟨Nat.le_trans hit.2 bound,ih _ tail rest⟩

/-- A recording replays a matching schedule when it supplies exactly the scheduled
presses in stable time order, with distinct IDs and quiet rests. -/
theorem Matches.replay {cs : List (InputCue K)} {xs : Timeline Nat K}
    (ok : Matches cs xs) (events : Timeline Nat (KeyChange K)) {now : Nat}
    (done : replayEnd cs ≤ now)
    (trace : (Press.edges events).map Press.toTap = xs.mergeSort Timed.noLater)
    (quiet : ∀ k s, rest k s ∈ cs → KeyChange.quiet k s events) :
    (∀ r ∈ (judge cs events now).results, r.1 = .hit) ∧
      (judge cs events now).unused = [] := by
  have seen : (Press.edges events).filter (·.tick ≤ now) = Press.edges events := by
    apply List.filter_eq_self.mpr
    intro e m
    have mem := List.mem_map_of_mem (f := Press.toTap) m
    rw [trace] at mem
    exact decide_eq_true (observed cs xs now ok done _ (List.mem_mergeSort.mp mem))
  have press := hits cs xs _ now ok done trace (Press.edges_unique events)
  have eq : Prompt.judge (prompts cs) events now =
      Prompt.judgePresses (prompts cs) (Press.edges events) now := by
    unfold Prompt.judge
    rw [seen]
  rw [← eq] at press
  refine ⟨judge_hits _ _ _ _ press.1 ?_,press.2⟩
  intro k s m
  exact (rest_hit_iff k s events now false).mpr
    ⟨Nat.le_trans (rest_end cs k s m) done,quiet k s m⟩

/-- Starting with all keys up, every fitting replay hits all rows and consumes every press. -/
theorem Fits.replay {cs : List (InputCue K)} {xs : Timeline Nat K} (fit : Fits cs xs)
    {now : Nat} (done : replayEnd cs ≤ now) :
    (∀ r ∈ (judge cs (tapTrace xs) now).results, r.1 = .hit) ∧
      (judge cs (tapTrace xs) now).unused = [] := by
  apply fit.1.replay _ done
  · rw [edges_eq,List.map_map,List.map_mergeSort (s := Timed.noLater) (by intros; rfl)]
    suffices ∀ i, (indexed i xs).map (Press.toTap ∘ asPress) = xs by rw [this]
    clear fit
    induction xs with
    | nil => intro i; rfl
    | cons x xs ih =>
      intro i
      rw [indexed,List.map_cons,ih]
      rfl
  intro k s m
  apply ((rest_hit_iff k s _ now false).mp _).2
  apply (rest_tapTrace_iff xs k s now).mpr
  refine ⟨Nat.le_trans (rest_end cs k s m) done,?_⟩
  intro x mem key
  exact fit.2 x mem s (by rw [key]; exact m)

end Gamelib.InputCue
