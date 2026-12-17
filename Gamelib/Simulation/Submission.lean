/-! Validate simultaneous submissions and collect choices in roster order. -/

namespace Gamelib

structure Submission (Player Choice : Type) where
  sender : Player
  round : Nat
  choice : Choice

namespace Submission
variable {P C : Type} [DecidableEq P]

def ofOrder (turn : Nat) (x : P × C) : Submission P C := ⟨x.1,turn,x.2⟩

private def select (turn : Nat) (received : List (Submission P C)) (p : P) :
    Option (P × C) := do
  let cmd ← received.find? fun r => r.sender == p && r.round == turn
  return (p,cmd.choice)

private theorem selected (turn : Nat) (received : List (Submission P C))
    (players : List P) (orders : List (P × C)) :
    players.mapM (select turn received) = some orders ↔
      orders.map Prod.fst = players ∧ ∀ x ∈ orders,
        received.find? (fun r => r.sender == x.1 && r.round == turn) = some (ofOrder turn x) := by
  induction players generalizing orders with
  | nil => cases orders <;> simp
  | cons p ps ih =>
    cases found : received.find? (fun r => r.sender == p && r.round == turn) with
    | none =>
      cases orders with
      | nil => simp [List.mapM_cons,select,found]
      | cons x xs =>
        simp [List.mapM_cons,select,found]
        grind
    | some cmd =>
      obtain ⟨sender,round,choice⟩ := cmd
      have matchKey := List.find?_some found
      simp at matchKey
      obtain ⟨rfl,rfl⟩ := matchKey
      cases orders with
      | nil => simp [List.mapM_cons,select,found,Option.bind_eq_some_iff]
      | cons x xs =>
        simp [List.mapM_cons,select,found,Option.bind_eq_some_iff,ih,ofOrder]
        grind

omit [DecidableEq P] in
private theorem perm_of_orders {orders : List (P × C)} {turn : Nat}
    {received : List (Submission P C)} (nd : (orders.map Prod.fst).Nodup)
    (len : received.length = orders.length)
    (mem : ∀ x ∈ orders, ofOrder turn x ∈ received) :
    (orders.map (ofOrder turn)).Perm received := by
  induction orders generalizing received with
  | nil => simp at len; simp [len]
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem x (by simp))
    simp only [List.map_cons,List.nodup_cons] at nd
    simp at len
    rw [List.map_cons]
    refine (List.Perm.cons _ (ih nd.2 (received := a ++ b) (by simp; omega) ?_)).trans
      List.perm_middle.symm
    intro y hy
    have different : ofOrder turn y ≠ ofOrder turn x := by
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨_,hy,congrArg sender eq⟩)
    simpa [different] using mem y (by simp [hy])

private theorem retrieve {received : List (Submission P C)} (turn : Nat) (x : P × C)
    (nd : (received.map sender).Nodup) (mem : ofOrder turn x ∈ received) :
    received.find? (fun r => r.sender == x.1 && r.round == turn) = some (ofOrder turn x) := by
  induction received with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | tail
    · subst r
      simp [ofOrder]
    · have ne : r.sender ≠ x.1 := fun e => nd.1 (List.mem_map.mpr ⟨_,tail,e.symm⟩)
      simp [ne,ih nd.2 tail]

end Submission

/-- Accept exactly one current submission per participant in roster order. -/
def collectRound {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    (received : List (Submission P C)) : Option (List (P × C)) :=
  if !players.isEmpty && players.Nodup && received.length == players.length then
    players.mapM (Submission.select turn received)
  else none

/-- The validated roster determines the order. Reconstructing the original
submissions from the result preserves every packet, including its turn. -/
theorem collectRound_iff {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    (received : List (Submission P C)) (orders : List (P × C)) :
    collectRound players turn received = some orders ↔
      players ≠ [] ∧ players.Nodup ∧ orders.map Prod.fst = players ∧
      (orders.map (Submission.ofOrder turn)).Perm received := by
  unfold collectRound
  have aux (b : Bool) (x : Option (List (P × C))) :
      (if b then x else none) = some orders ↔ b ∧ x = some orders := by cases b <;> simp
  rw [aux,Submission.selected]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq,
    show players.isEmpty = false ↔ players ≠ [] by simp]
  constructor
  · rintro ⟨⟨⟨ne,nd⟩,len⟩,ord,found⟩
    refine ⟨ne,nd,ord,Submission.perm_of_orders (ord ▸ nd) ?_ ?_⟩
    · simpa [← ord] using len
    · exact fun x hx => List.mem_of_find?_eq_some (found x hx)
  · rintro ⟨ne,nd,ord,perm⟩
    have len := perm.length_eq
    have unique := (perm.map Submission.sender).nodup_iff
    simp [Function.comp_def,Submission.ofOrder,ord] at unique
    refine ⟨⟨⟨ne,nd⟩,by simpa [← ord] using len.symm⟩,ord,fun x hx => ?_⟩
    exact Submission.retrieve _ _ (unique.mp nd) (perm.subset (List.mem_map_of_mem hx))

theorem collectRound_perm {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    {xs ys : List (Submission P C)} (perm : xs.Perm ys) :
    collectRound players turn xs = collectRound players turn ys := by
  apply Option.ext
  intro orders
  rw [collectRound_iff,collectRound_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans perm,fun h => h.trans perm.symm⟩

end Gamelib
