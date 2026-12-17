import Gamelib.Core.Deck.Replay
import Gamelib.Core.Grouping.Hashed

/-! Encode requests by looking up the earliest remaining occurrence of each card. -/

namespace Gamelib.Deck
variable {A : Type} [DecidableEq A]

namespace Encoding

private def positions : List (A × Nat) → A → List Nat
  | [], _ => []
  | p :: ps, x => if p.1 = x then p.2 :: positions ps x else positions ps x

private theorem missing (ps : List (A × Nat)) (x : A) :
    positions ps x = [] ↔ x ∉ ps.map Prod.fst := by
  induction ps with
  | nil => simp [positions]
  | cons p ps ih => by_cases h : p.1 = x <;> simp [positions,h,ih,Ne.symm]

private theorem occurs {ps : List (A × Nat)} {x : A} {n : Nat} {ns : List Nat}
    (h : positions ps x = n :: ns) : (x,n) ∈ ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : p.1 = x
    · simp [positions,e] at h
      rw [← e,← h.1]
      exact .head _
    · exact .tail _ (ih (by simpa [positions,e] using h))

private theorem first {ps : List (A × Nat)} {x : A} {n : Nat} {ns : List Nat}
    (sorted : ps.Pairwise (fun a b => a.2 < b.2)) (h : positions ps x = n :: ns) :
    let i := (ps.map Prod.fst).idxOf x
    ps.findIdx (fun p => decide (n ≤ p.2)) = i ∧ i < ps.length ∧
      ∀ y, positions (ps.eraseIdx i) y = if x = y then ns else positions ps y := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : p.1 = x
    · simp [positions,e] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [List.findIdx_cons,e]
      intro y
      by_cases eq : x = y <;> simp [positions,e,eq]
    · have tail : positions ps x = n :: ns := by simpa [positions,e] using h
      obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted
      have lt : p.2 < n := before (x,n) (occurs tail)
      obtain ⟨idx,bound,update⟩ := ih rest tail
      simp [List.findIdx_cons,List.idxOf_cons,e,Nat.not_le.mpr lt,idx,bound]
      intro y
      by_cases eq : x = y
      · subst y
        simp [positions,e,update]
      · simp [positions,update,eq]

variable [Hashable A]

private def build (ps : List (A × Nat)) : Std.HashMap A (List Nat) :=
  groupValuesByKey Prod.fst Prod.snd ps

private def Aligned (ps : List (A × Nat)) (m : Std.HashMap A (List Nat)) :=
  ∀ x, m.getD x [] = positions ps x

private theorem aligned (ps : List (A × Nat)) : Aligned ps (build ps) := by
  intro x
  rw [build,groupValuesByKey_snd]
  induction ps with
  | nil => rfl
  | cons p ps ih => by_cases e : p.1 = x <;> simp [positions,e,ih]

private def encode (deck : Index (A × Nat)) (m : Std.HashMap A (List Nat))
    (acc : List Nat) : List A → Option (List Nat)
  | [] => some acc.reverse
  | x :: rest => do
    let n :: ns := m.getD x [] | none
    let i := deck.partitionPoint (fun p => decide (n ≤ p.2))
    let (_,next) ← deck.draw? i
    encode next (m.insert x ns) (i :: acc) rest

private theorem encode_eq (deck : Index (A × Nat)) (m : Std.HashMap A (List Nat))
    (acc : List Nat) (wanted : List A)
    (sorted : deck.toList.Pairwise (fun a b => a.2 < b.2)) (ok : Aligned deck.toList m) :
    encode deck m acc wanted =
      (ticketsFor (deck.toList.map Prod.fst) wanted).map (acc.reverse ++ ·) := by
  induction wanted generalizing deck m acc with
  | nil => simp [encode,ticketsFor]
  | cons x rest ih =>
    let i := (deck.toList.map Prod.fst).idxOf x
    cases lookup : m.getD x [] with
    | nil =>
      have miss := (missing deck.toList x).mp ((ok x).symm.trans lookup)
      have fail := mt List.idxOf_lt_length_iff.mp miss
      simp only [encode,lookup,ticketsFor,ite_eq_right fail,Option.map_none]
    | cons n ns =>
      obtain ⟨idx,bound,update⟩ := first sorted ((ok x).symm.trans lookup)
      have point := deck.partitionPoint_eq (fun p => decide (n ≤ p.2))
        (sorted.imp (by intro a b lt; simp; omega))
      rw [idx] at point
      have lt : i < deck.size := by simpa using bound
      have pass : i < (deck.toList.map Prod.fst).length := by simpa using lt
      cases hit : deck.draw? i with
      | none => exact absurd lt (Nat.not_lt.mpr ((deck.draw?_none_iff _).mp hit))
      | some pair =>
        obtain ⟨v,next⟩ := pair
        have eq := (Index.draw?_result hit).2.1
        have ok' : Aligned next.toList (m.insert x ns) := by
          intro y
          rw [eq,Std.HashMap.getD_insert,ok y,update]
          simp
        have sorted' : next.toList.Pairwise (fun a b => a.2 < b.2) := by
          rw [eq]
          exact sorted.sublist (List.eraseIdx_sublist _ i)
        change deck.partitionPoint _ = i at point
        simp only [encode,lookup,point,hit,bind,Option.bind]
        rw [ih _ _ _ sorted' ok',eq,← eraseIdx_map,ticketsFor,ite_eq_left pass]
        cases ticketsFor ((deck.toList.map Prod.fst).eraseIdx i) rest <;> simp [i]

end Encoding

open Encoding in
/-- Encode requests using a hash table of original positions. Each draw takes
the first remaining copy. Return none if any requested copy is unavailable. -/
def ticketsForIndexed [Hashable A] (xs wanted : List A) : Option (List Nat) :=
  if wanted.isEmpty then some [] else
    let ps := xs.zipIdx
    encode (prepare ps) (build ps) [] wanted

open Encoding in
theorem ticketsForIndexed_eq [Hashable A] (xs wanted : List A) :
    ticketsForIndexed xs wanted = ticketsFor xs wanted := by
  have sorted : xs.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    apply List.pairwise_iff_getElem.mpr
    intros
    simp_all
  have eq := encode_eq (prepare xs.zipIdx) (build xs.zipIdx) [] wanted
    (by simpa using sorted) (by simpa using aligned xs.zipIdx)
  cases wanted <;> simp_all [ticketsForIndexed,List.zipIdx_map_fst,ticketsFor]

end Gamelib.Deck
