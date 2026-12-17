import Gamelib.Verification.Model.Lasso

namespace Gamelib

/-- A run starts at the designated state and stutters at dead ends. -/
def Model.Run {S : Type} (m : Model S) (start : S) (run : Nat → S) : Prop :=
  run 0 = start ∧ ∀ i, run (i+1) ∈ m.successors (run i)

namespace LTL
variable {S : Type}

/-- Infinite-stream semantics. Strong until requires a finite witness. -/
def Holds (run : Nat → S) : LTL S → Nat → Prop
  | .atom p, i => p (run i) = true
  | .neg p, i => ¬ Holds run p i
  | .both p q, i => Holds run p i ∧ Holds run q i
  | .next p, i => Holds run p (i+1)
  | .untilOp p q, i => ∃ j ≥ i, Holds run q j ∧ ∀ k, i ≤ k → k < j → Holds run p k

theorem until_iff (p q : LTL S) (run : Nat → S) (i : Nat) :
    (p.untilOp q).Holds run i ↔ q.Holds run i ∨
      (p.Holds run i ∧ (p.untilOp q).Holds run (i+1)) := by
  simp only [Holds]
  constructor
  · rintro ⟨j,le,hq,hp⟩
    by_cases e : i = j
    · exact .inl (e.symm ▸ hq)
    · exact .inr ⟨hp i (by omega) (by omega),j,by omega,hq,fun k a b => hp k (by omega) b⟩
  · rintro (hq | ⟨hp,j,le,hq,h⟩)
    · exact ⟨i,by omega,hq,by intros; omega⟩
    · refine ⟨j,by omega,hq,fun k a b => ?_⟩
      by_cases e : k = i
      · exact e.symm ▸ hp
      · exact h k (by omega) b

theorem implies_iff (p q : LTL S) (run : Nat → S) (i : Nat) :
    (p.implies q).Holds run i ↔ (p.Holds run i → q.Holds run i) := by
  simp [implies,Holds]

theorem eventually_iff (p : LTL S) (run : Nat → S) (i : Nat) :
    p.eventually.Holds run i ↔ ∃ j ≥ i, p.Holds run j := by
  simp [eventually,Holds]

theorem always_iff (p : LTL S) (run : Nat → S) (i : Nat) :
    p.always.Holds run i ↔ ∀ j ≥ i, p.Holds run j := by
  simp [always,Holds,eventually_iff]

end LTL
end Gamelib

namespace Gamelib.LTL.Tableau

/-- A mark records only temporal truth choices. Boolean operators combine subtrees. -/
inductive Mark where
  | leaf
  | pair (left right : Mark)
  | bit (value : Bool) (child : Mark)
  deriving DecidableEq, Hashable

abbrev Node (S : Type) := S × Mark

structure Table (S : Type) where
  letters : List Mark
  read : Node S → Bool
  previous : S → Node S → Mark
  visits : List (Node S → Bool)

variable {S : Type}

def left (x : Node S) : Node S := (x.1,match x.2 with | .pair a _ => a | _ => .leaf)
def right (x : Node S) : Node S := (x.1,match x.2 with | .pair _ b => b | _ => .leaf)
def child (x : Node S) : Node S := (x.1,match x.2 with | .bit _ a => a | _ => .leaf)
def value (x : Node S) : Bool := match x.2 with | .bit b _ => b | _ => false

def pairTable (a b : Table S) : Table S :=
  ⟨a.letters.flatMap fun x => b.letters.map (.pair x),
    fun t => a.read (left t) && b.read (right t),
    fun s t => .pair (a.previous s (left t)) (b.previous s (right t)),
    a.visits.map (· ∘ left) ++ b.visits.map (· ∘ right)⟩

def withBit (a : Table S) (step : S → Node S → Mark → Bool) : Table S :=
  ⟨a.letters.flatMap fun x => [.bit false x,.bit true x],value,
    fun s t =>
      let now := a.previous s (child t)
      .bit (step s t now) now,
    a.visits.map (· ∘ child)⟩

def untilTable (a b : Table S) : Table S :=
  let t := withBit (pairTable a b) fun s next now =>
    b.read (right (s,now)) || (a.read (left (s,now)) && value next)
  {t with visits := (fun x => !value x || b.read (right (child x)))::t.visits}

def compile : LTL S → Table S
  | .atom p => ⟨[.leaf],fun x => p x.1,fun _ _ => .leaf,[]⟩
  | .neg p => let a := compile p; {a with read := fun t => !a.read t}
  | .both p q => pairTable (compile p) (compile q)
  | .next p => let a := compile p; withBit a fun _ t _ => a.read (child t)
  | .untilOp p q => untilTable (compile p) (compile q)

/-- Predict product size without constructing the alphabet. -/
def choices : LTL S → Nat
  | .atom _ => 1
  | .neg p => choices p
  | .both p q => choices p * choices q
  | .next p => 2 * choices p
  | .untilOp p q => 2 * (choices p * choices q)

def Recurs {A : Type} (accept : A → Bool) (xs : Nat → A) :=
  ∀ i, ∃ j ≥ i, accept (xs j) = true

structure Annotation (a : Table S) (run : Nat → S) (marks : Nat → Mark) : Prop where
  member : ∀ i, marks i ∈ a.letters
  step : ∀ i, a.previous (run i) (run (i+1),marks (i+1)) = marks i
  fair : ∀ v ∈ a.visits, Recurs v (fun j => (run j,marks j))

private theorem pairAnnotation {a b : Table S} {run : Nat → S} {x y : Nat → Mark}
    (ha : Annotation a run x) (hb : Annotation b run y) :
    Annotation (pairTable a b) run (fun i => .pair (x i) (y i)) := by
  constructor
  · exact fun i => List.mem_flatMap.mpr ⟨_,ha.member i,List.mem_map.mpr ⟨_,hb.member i,rfl⟩⟩
  · intro i
    simp [pairTable,left,right,ha.step,hb.step]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact ha.fair w hw
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact hb.fair w hw

private theorem bitAnnotation {a : Table S} {run : Nat → S} {x : Nat → Mark}
    (ha : Annotation a run x) (step : S → Node S → Mark → Bool) (bs : Nat → Bool)
    (eq : ∀ i, step (run i) (run (i+1),.bit (bs (i+1)) (x (i+1))) (x i) = bs i) :
    Annotation (withBit a step) run (fun i => .bit (bs i) (x i)) := by
  constructor
  · intro i
    refine List.mem_flatMap.mpr ⟨_,ha.member i,?_⟩
    cases bs i <;> simp
  · intro i
    simp [withBit,child,ha.step,eq]
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ha.fair w hw

/-- Every stream has consistent marks that discharge every until obligation. -/
theorem annotate (p : LTL S) (run : Nat → S) :
    ∃ x : Nat → Mark, Annotation (compile p) run x ∧
      ∀ i, (compile p).read (run i,x i) = true ↔ p.Holds run i := by
  classical
  induction p with
  | atom f =>
    exact ⟨fun _ => .leaf,⟨fun _ => by simp [compile],fun _ => rfl,
      fun _ h => by simp [compile] at h⟩,fun _ => Iff.rfl⟩
  | neg p ih =>
    obtain ⟨x,a,h⟩ := ih
    exact ⟨x,⟨a.member,a.step,a.fair⟩,fun i => by simp [compile,Holds,← h]⟩
  | both p q ih jh =>
    obtain ⟨x,a,h⟩ := ih
    obtain ⟨y,b,g⟩ := jh
    exact ⟨_,pairAnnotation a b,fun i => by simp [compile,pairTable,left,right,h,g,Holds]⟩
  | next p ih =>
    obtain ⟨x,a,h⟩ := ih
    exact ⟨_,bitAnnotation a (fun _ t _ => (compile p).read (child t))
      (fun i => (compile p).read (run (i+1),x (i+1))) (fun _ => rfl),fun i => h (i+1)⟩
  | untilOp p q ih jh =>
    obtain ⟨x,a,h⟩ := ih
    obtain ⟨y,b,g⟩ := jh
    let bs := fun i => decide ((p.untilOp q).Holds run i)
    have ann := bitAnnotation (pairAnnotation a b) (fun s next now =>
      (compile q).read (right (s,now)) || ((compile p).read (left (s,now)) && value next))
      bs (by
        intro i
        apply Bool.eq_iff_iff.mpr
        simp only [left,right,value,Bool.or_eq_true,Bool.and_eq_true,h,g,bs,decide_eq_true_eq]
        exact (until_iff p q run i).symm)
    refine ⟨fun i => .bit (bs i) (.pair (x i) (y i)),⟨ann.member,ann.step,?_⟩,
      fun i => decide_eq_true_eq .. |>.to_iff⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · intro i
      by_cases e : (p.untilOp q).Holds run i
      · obtain ⟨j,le,hq,_⟩ := e
        exact ⟨j,le,by simp [child,right,g,hq]⟩
      · exact ⟨i,by omega,by simp [value,bs,e]⟩
    · exact ann.fair v hv

end Gamelib.LTL.Tableau
