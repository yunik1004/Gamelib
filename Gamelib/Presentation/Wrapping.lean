import Gamelib.Core.Threshold.Basic

namespace Gamelib.LineWrap
variable {T : Type} (accept : List T → Bool)

/-- Each line is nonempty and accepted. Reading in order recovers every input token. -/
def Valid (tokens : List T) (lines : List (List T)) : Prop :=
  lines.flatten = tokens ∧ ∀ line ∈ lines, line ≠ [] ∧ accept line

-- Cache line counts so comparing two suffixes takes constant time.
private structure Layout (T : Type) where
  lines : List (List T)
  count : Nat
  size : count = lines.length

private def Layout.push (tail : Layout T) (line : List T) : Layout T :=
  ⟨line :: tail.lines,tail.count + 1,by simp [tail.size]⟩

private def best : List (Layout T) → Option (Layout T)
  | [] => none
  | x :: xs =>
    match best xs with
    | none => some x
    | some y => if x.count < y.count then some x else some y

private theorem best_spec (xs : List (Layout T)) :
    (∀ x, best xs = some x → x ∈ xs) ∧
    ∀ y ∈ xs, ∃ x, best xs = some x ∧ x.lines.length ≤ y.lines.length := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    rw [best]
    cases eq : best xs with
    | none =>
      have empty : ∀ y ∈ xs, False := by
        intro y mem
        obtain ⟨_,hit,_⟩ := ih.2 y mem
        simp [eq] at hit
      simp
      grind
    | some y =>
      have mem := ih.1 y eq
      have le : ∀ z ∈ xs, y.lines.length ≤ z.lines.length := by
        intro z hz
        obtain ⟨w,hit,small⟩ := ih.2 z hz
        rw [eq] at hit
        cases hit
        exact small
      simp only [x.size,y.size]
      split <;> simp <;> grind

-- Each entry pairs an open first line with a completed suffix.
private abbrev Choices (T : Type) := List (List T × Layout T)

private def finish (choices : Choices T) :=
  best (choices.filterMap fun (line,tail) =>
    if accept line then some (tail.push line) else none)

private def extend (x : T) (done : Option (Layout T)) (choices : Choices T) : Choices T :=
  (done.toList.map fun tail => ([x],tail)) ++
    choices.map (fun (line,tail) => (x :: line,tail))

private def build : List T → Option (Layout T) × Choices T
  | [] => (some ⟨[],0,rfl⟩,[])
  | x :: xs =>
    let (done,choices) := build xs
    let next := extend x done choices
    (finish accept next,next)

private def Optimal (tokens : List T) (done : Option (Layout T)) :=
  (∀ r, done = some r → Valid accept tokens r.lines) ∧
  ∀ lines, Valid accept tokens lines →
    ∃ r, done = some r ∧ r.lines.length ≤ lines.length

private def Complete (tokens : List T) (choices : Choices T) :=
  (∀ line tail, (line,tail) ∈ choices →
    line ≠ [] ∧ line ++ tail.lines.flatten = tokens ∧ Valid accept tail.lines.flatten tail.lines) ∧
  ∀ line rest, line ≠ [] → line ++ rest.flatten = tokens →
    Valid accept rest.flatten rest →
    ∃ tail, (line,tail) ∈ choices ∧ tail.lines.length ≤ rest.length

private theorem extend_complete (x : T) {xs : List T} {done : Option (Layout T)}
    {choices : Choices T} (opt : Optimal accept xs done) (all : Complete accept xs choices) :
    Complete accept (x :: xs) (extend x done choices) := by
  constructor
  · intro line tail mem
    simp [extend] at mem
    rcases mem with ⟨eq,rfl⟩ | ⟨first,hit,rfl⟩
    · obtain ⟨flat,ok⟩ := opt.1 _ eq
      exact ⟨by simp,by simp [flat],rfl,ok⟩
    · obtain ⟨_,flat,ok⟩ := all.1 _ _ hit
      exact ⟨by simp,by simp [flat],ok⟩
  · intro line rest ne flat valid
    cases line with
    | nil => contradiction
    | cons a line =>
      rw [List.cons_append] at flat
      obtain ⟨rfl,eq⟩ := List.cons.inj flat
      cases line with
      | nil =>
        obtain ⟨r,hit,le⟩ := opt.2 rest ⟨eq,valid.2⟩
        exact ⟨r,by simp [extend,hit],le⟩
      | cons b bs =>
        obtain ⟨t,hit,le⟩ := all.2 _ _ (by simp) eq valid
        exact ⟨t,List.mem_append_right _ (List.mem_map.mpr ⟨_,hit,rfl⟩),le⟩

private theorem finish_optimal {x : T} {xs : List T} {choices : Choices T}
    (all : Complete accept (x :: xs) choices) :
    Optimal accept (x :: xs) (finish accept choices) := by
  unfold finish
  constructor
  · intro r hit
    obtain ⟨⟨line,tail⟩,mem,eq⟩ := List.mem_filterMap.mp ((best_spec _).1 r hit)
    obtain ⟨ne,flat,ok⟩ := all.1 _ _ mem
    simp only at eq
    split at eq
    · cases eq
      exact ⟨flat,List.forall_mem_cons.mpr ⟨⟨ne,by assumption⟩,ok.2⟩⟩
    · contradiction
  · intro lines valid
    cases lines with
    | nil => simp [Valid] at valid
    | cons line rest =>
      obtain ⟨flat,each⟩ := valid
      obtain ⟨⟨ne,can⟩,ok⟩ := List.forall_mem_cons.mp each
      obtain ⟨tail,mem,le⟩ := all.2 line rest ne flat ⟨rfl,ok⟩
      have included : tail.push line ∈ choices.filterMap (fun (l,t) =>
          if accept l then some (t.push l) else none) :=
        List.mem_filterMap.mpr ⟨(line,tail),mem,by simp [can]⟩
      obtain ⟨r,hit,bound⟩ := (best_spec _).2 _ included
      exact ⟨r,hit,Nat.le_trans bound (Nat.succ_le_succ le)⟩

private theorem build_spec (tokens : List T) :
    Optimal accept tokens (build accept tokens).1 ∧ Complete accept tokens (build accept tokens).2 := by
  induction tokens with
  | nil =>
    simp [Optimal,Complete,build,Valid]
    grind
  | cons x xs ih =>
    have all := extend_complete accept x ih.1 ih.2
    exact ⟨finish_optimal accept all,all⟩

/-- Minimize the number of lines. Prefer a longer first line on ties.
Any nonempty contiguous token sequence may form a line if the supplied test accepts it. -/
def wrap (tokens : List T) := (build accept tokens).1.map Layout.lines

theorem wrap_sound {tokens : List T} {lines : List (List T)}
    (hit : wrap accept tokens = some lines) :
    Valid accept tokens lines ∧
      ∀ other, Valid accept tokens other → lines.length ≤ other.length := by
  obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
  have opt := (build_spec accept tokens).1
  refine ⟨opt.1 r eq,?_⟩
  intro other valid
  obtain ⟨t,hit,le⟩ := opt.2 other valid
  rw [eq] at hit
  cases hit
  exact le

theorem wrap_none_iff (tokens : List T) :
    wrap accept tokens = none ↔ ∀ lines, ¬ Valid accept tokens lines := by
  constructor
  · intro miss lines valid
    obtain ⟨r,hit,_⟩ := (build_spec accept tokens).1.2 lines valid
    simp [wrap,hit] at miss
  · intro no
    cases h : wrap accept tokens with
    | none => rfl
    | some lines => exact (no lines (wrap_sound accept h).1).elim

inductive Issue where
  | noLayout
  | overflow (needed limit : Nat)
  deriving DecidableEq, Repr

/-- Distinguish an impossible break pattern from a box with too few lines. -/
def fit (tokens : List T) (limit : Nat) : Except Issue (List (List T)) :=
  match wrap accept tokens with
  | none => .error .noLayout
  | some lines =>
    if lines.length ≤ limit then .ok lines else .error (.overflow lines.length limit)

theorem fit_iff (tokens : List T) (limit : Nat) :
    (fit accept tokens limit).toOption.isSome ↔
      ∃ lines, Valid accept tokens lines ∧ lines.length ≤ limit := by
  unfold fit
  cases hit : wrap accept tokens with
  | none => simp [Except.toOption,(wrap_none_iff accept tokens).mp hit]
  | some lines =>
    obtain ⟨valid,least⟩ := wrap_sound accept hit
    dsimp only
    split
    · exact iff_of_true rfl ⟨lines,valid,by assumption⟩
    · rename_i tooMany
      exact iff_of_false (by simp [Except.toOption]) fun ⟨_,ok,le⟩ => tooMany (Nat.le_trans (least _ ok) le)

theorem fit_sound {tokens : List T} {limit : Nat} {lines : List (List T)}
    (hit : fit accept tokens limit = .ok lines) :
    Valid accept tokens lines ∧ lines.length ≤ limit := by
  unfold fit at hit
  split at hit
  · contradiction
  · rename_i found eq
    split at hit
    · cases hit
      exact ⟨(wrap_sound accept eq).1,by assumption⟩
    · contradiction

/-- One text sample with fixed break rules and a width metric for complete lines. -/
structure Box (Token : Type) where
  tokens : List Token
  limit : Nat
  measure : List Token → Nat
  allowed : List Token → Bool := fun _ => true

namespace Box
variable (box : Box T)

/-- Measure whole lines so that spacing and shaping can depend on their contents. -/
def layout (width : Nat) :=
  fit (fun line => box.allowed line && box.measure line ≤ width) box.tokens box.limit

def Fits (width : Nat) : Prop :=
  ∃ lines, Valid box.allowed box.tokens lines ∧ lines.length ≤ box.limit ∧
    ∀ line ∈ lines, box.measure line ≤ width

theorem layout_iff (width : Nat) : (box.layout width).toOption.isSome ↔ box.Fits width := by
  unfold layout Fits
  rw [fit_iff]
  apply exists_congr
  intro lines
  simp only [Valid,Bool.and_eq_true,decide_eq_true_eq]
  grind

theorem Fits.mono {b : Box T} {w v : Nat} (h : b.Fits w) (le : w ≤ v) : b.Fits v := by
  obtain ⟨lines,valid,length,bound⟩ := h
  exact ⟨lines,valid,length,fun line mem => Nat.le_trans (bound line mem) le⟩

/-- Find the least width that fits the sample. Failure means no width can fit it. -/
def minimumWidth : Except Issue Nat :=
  match fit box.allowed box.tokens box.limit with
  | .error issue => .error issue
  | .ok lines =>
    .ok (Threshold.least (fun w => (box.layout w).toOption.isSome) ((lines.map box.measure).max?.getD 0))

theorem minimumWidth_spec :
    match box.minimumWidth with
    | .error _ => ∀ width, ¬ box.Fits width
    | .ok w => box.Fits w ∧ ∀ width, box.Fits width → w ≤ width := by
  unfold minimumWidth
  cases h : fit box.allowed box.tokens box.limit with
  | error issue =>
    intro width ok
    obtain ⟨lines,valid,len,_⟩ := ok
    have yes := (fit_iff box.allowed box.tokens box.limit).mpr ⟨lines,valid,len⟩
    rw [h] at yes
    contradiction
  | ok lines =>
    obtain ⟨valid,len⟩ := fit_sound _ h
    refine Threshold.least_spec _ _ box.layout_iff (fun h le => h.mono le) _ ⟨lines,valid,len,?_⟩
    intro line mem
    have member := List.mem_map_of_mem (f := box.measure) mem
    cases eq : (lines.map box.measure).max? with
    | none =>
      rw [List.max?_eq_none_iff.mp eq] at member
      contradiction
    | some v => exact (List.max?_eq_some_iff.mp eq).2 _ member

end Box

/-- A shared box needs at least one sample. A blocked sample cannot fit at any width. -/
inductive WidthResult (Id : Type) where
  | empty
  | blocked (sample : Id) (issue : Issue)
  | sized (sample : Id) (width : Nat)
  deriving Repr, DecidableEq

variable {Id : Type} (sample : Id → Box T)

/-- Return the first sample requiring the widest box, or the first impossible sample. -/
def sharedWidth : List Id → WidthResult Id
  | [] => .empty
  | i :: ids =>
    match (sample i).minimumWidth with
    | .error issue => .blocked i issue
    | .ok w =>
      match sharedWidth ids with
      | .empty => .sized i w
      | .blocked j issue => .blocked j issue
      | .sized j v => if w < v then .sized j v else .sized i w

def WidthSpec (ids : List Id) : WidthResult Id → Prop
  | .empty => ids = []
  | .blocked i issue => i ∈ ids ∧ (sample i).minimumWidth = .error issue ∧
      ∀ width, ¬ (sample i).Fits width
  | .sized i w => i ∈ ids ∧ (∀ j ∈ ids, (sample j).Fits w) ∧
      ∀ v, (sample i).Fits v → w ≤ v

/-- Every sample fits the reported width. The named sample rules out every smaller width. -/
theorem sharedWidth_sound (ids : List Id) : WidthSpec sample ids (sharedWidth sample ids) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have spec := (sample i).minimumWidth_spec
    rw [sharedWidth]
    cases h : (sample i).minimumWidth <;> rw [h] at spec
    case error issue => exact ⟨by simp,h,spec⟩
    case ok w =>
      obtain ⟨fits,least⟩ := spec
      cases eq : sharedWidth sample ids <;> rw [eq] at ih
      case empty =>
        change ids = [] at ih
        subst ids
        exact ⟨by simp,by simpa using fits,least⟩
      case blocked j issue =>
        exact ⟨List.mem_cons_of_mem i ih.1,ih.2⟩
      case sized j v =>
        obtain ⟨mem,all,needed⟩ := ih
        dsimp only
        split
        · rename_i lt
          exact ⟨List.mem_cons_of_mem i mem,
            List.forall_mem_cons.mpr ⟨fits.mono (Nat.le_of_lt lt),all⟩,needed⟩
        · rename_i ge
          exact ⟨by simp,List.forall_mem_cons.mpr
            ⟨fits,fun k hk => (all k hk).mono (Nat.le_of_not_lt ge)⟩,least⟩

theorem sharedWidth_iff {ids : List Id} {i : Id} {w : Nat}
    (hit : sharedWidth sample ids = .sized i w) (width : Nat) :
    (∀ j ∈ ids, (sample j).Fits width) ↔ w ≤ width := by
  have spec := sharedWidth_sound sample ids
  rw [hit] at spec
  obtain ⟨mem,all,least⟩ := spec
  exact ⟨fun fits => least width (fits i mem),fun le j hj => (all j hj).mono le⟩

end Gamelib.LineWrap
