import Gamelib.Verification.Stream

namespace Gamelib.LTL.Tableau
variable {S : Type}

def Table.obligations (t : Table S) :=
  if t.visits.isEmpty then [fun _ => true] else t.visits

/-- Each reachable node has a rank. Edges at the same rank must skip
the designated recurring predicate for that rank. -/
structure Certificate (S : Type) where
  rank : Node S → Option Nat
  missing : Nat → Nat

namespace Certificate
variable (c : Certificate S) (t : Table S)

def descends (src dst : Node S) : Bool :=
  match c.rank src, c.rank dst with
  | none, _ => true
  | some _, none => false
  | some i, some j => j < i || (j == i && (t.obligations[c.missing i]?).any fun v => !v src)

def verifies (m : Model S) (start : S) : Bool :=
  (t.letters.all fun x => t.read (start,x) || (c.rank (start,x)).isSome) &&
  m.states.all fun s => (m.successors s).all fun u => t.letters.all fun b =>
    c.descends t (s,t.previous s (u,b)) (u,b)

private theorem noFair (xs : Nat → Node S)
    (edge : ∀ k, c.descends t (xs k) (xs (k+1)) = true)
    (fair : ∀ v ∈ t.obligations, Recurs v xs)
    (n i : Nat) (hi : c.rank (xs n) = some i) : False := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    by_cases lower : ∃ k j, c.rank (xs k) = some j ∧ j < i
    · obtain ⟨k,j,h,lt⟩ := lower
      exact ih j lt k h
    have stay : ∀ k, c.rank (xs k) = some i → c.rank (xs (k+1)) = some i ∧
        ∃ v, t.obligations[c.missing i]? = some v ∧ v (xs k) = false := by
      intro k hk
      have e := edge k
      cases hr : c.rank (xs (k+1)) with
      | none => simp [descends,hk,hr] at e
      | some j =>
        have ge : ¬ j < i := fun lt => lower ⟨_,_,hr,lt⟩
        cases hv : t.obligations[c.missing i]? with
        | none => simp [descends,hk,hr,ge,hv] at e
        | some v =>
          simp [descends,hk,hr,ge,hv] at e
          exact ⟨congrArg some e.1,v,rfl,e.2⟩
    have fixed : ∀ k ≥ n, c.rank (xs k) = some i := by
      intro k hk
      obtain ⟨d,rfl⟩ := Nat.le.dest hk
      induction d with
      | zero => exact hi
      | succ d hd => exact (stay _ (hd (by omega))).1
    obtain ⟨v,hv,_⟩ := (stay n hi).2
    obtain ⟨k,ge,yes⟩ := fair v (List.mem_of_getElem? hv) n
    obtain ⟨w,hw,no⟩ := (stay k (fixed k ge)).2
    rw [hv] at hw
    cases hw
    simp [yes] at no

theorem verifies_sound [DecidableEq S] {m : Model S} {start : S} {p : LTL S}
    (valid : m.valid = true) (mem : start ∈ m.states)
    (checked : c.verifies (compile p) m start = true)
    (run : Nat → S) (hr : m.Run start run) : p.Holds run 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,a,h⟩ := annotate p run
  have states : ∀ i, run i ∈ m.states := by
    intro i
    induction i with
    | zero => rwa [hr.1]
    | succ i ih =>
      have edge := hr.2 i
      unfold Model.successors at edge
      split at edge
      · simpa [List.mem_singleton.mp edge] using ih
      · exact (m.valid_iff.mp valid).2 _ ih _ edge
  simp only [verifies,Bool.and_eq_true,List.all_eq_true] at checked
  have root := checked.1 _ (a.member 0)
  rw [← hr.1,Bool.or_eq_true,h] at root
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (root.resolve_left bad)
  apply c.noFair (compile p) (fun k => (run k,x k)) _ _ 0 i hi
  · intro k
    have e := checked.2 _ (states k) _ (hr.2 k) _ (a.member (k+1))
    rwa [a.step k] at e
  · intro v hv
    unfold Table.obligations at hv
    split at hv
    · cases List.mem_singleton.mp hv
      exact fun i => ⟨i,Nat.le_refl _,rfl⟩
    · exact a.fair v hv

end Certificate
end Gamelib.LTL.Tableau
