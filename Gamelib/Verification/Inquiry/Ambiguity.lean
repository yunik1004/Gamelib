import Gamelib.Verification.Inquiry.Replay

namespace Gamelib.Inquiry

variable {S Q R H : Type} [DecidableEq R]
variable (reply : Q → S → R) (secret : S → H) (questions : List Q)
variable (cost : Q → Nat)
variable [DecidableEq H]

/-- Find two scenarios with distinct secrets and identical replies to the entire
menu. Split the scenarios once per question, without trying question orders. -/
def ambiguity? : List Q → List S → Option (S × S)
  | _, [] => none
  | [], s :: rest => (rest.find? (fun x => secret x != secret s)).map (s,·)
  | q :: qs, s :: rest =>
    let cases := s :: rest
    if cases.all (fun x => secret x == secret s) then none else
    ((cases.map (reply q)).eraseDups).findSome? fun r =>
      ambiguity? qs (branch reply cases q r)

theorem ambiguity_some {menu : List Q} {cases : List S} {x y : S}
    (hit : ambiguity? reply secret menu cases = some (x,y)) :
    x ∈ cases ∧ y ∈ cases ∧ secret x ≠ secret y ∧ ∀ q ∈ menu, reply q x = reply q y := by
  induction menu generalizing cases with
  | nil =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?] at hit
      obtain ⟨t,found,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      have diff := List.find?_some found
      exact ⟨by simp,.tail _ (List.mem_of_find?_eq_some found),by simpa [ne_comm] using diff,by simp⟩
  | cons q qs ih =>
    cases cases with
    | nil => simp [ambiguity?] at hit
    | cons s rest =>
      rw [ambiguity?] at hit
      split at hit
      · contradiction
      obtain ⟨_,r,_,_,bad,_⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨left,right,diff,same⟩ := ih bad
      obtain ⟨hx,h⟩ := List.mem_filter.mp left
      obtain ⟨hy,k⟩ := List.mem_filter.mp right
      refine ⟨hx,hy,diff,?_⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm
      · exact same a tail

variable [DecidableEq Q]

theorem SolvesWith.clear {cases : List S} {depth money : Nat} {tree : Tree Q R H}
    (ok : SolvesWith reply secret questions cost cases depth money tree) :
    ambiguity? reply secret (questions.filter fun q => cost q ≤ money) cases = none := by
  cases hit : ambiguity? reply secret (questions.filter fun q => cost q ≤ money) cases with
  | none => rfl
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨hx,hy,diff,same⟩ := ambiguity_some reply secret hit
    have eq := runWith_eq reply questions cost (x := x) (y := y) depth money tree
      (fun q m le => same q (List.mem_filter.mpr ⟨m,decide_eq_true le⟩))
    rw [ok.2 x hx,ok.2 y hy] at eq
    exact (diff (Option.some.inj eq)).elim

private theorem tabulate {B : Type} (valid : R → B → Prop) (rs : List R)
    (each : ∀ r ∈ rs, ∃ b, valid r b) :
    ∃ bs : List (R × B), ∀ r ∈ rs, ∃ b, bs.lookup r = some b ∧ valid r b := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨b,works⟩ := each r (by simp)
    obtain ⟨bs,ok⟩ := ih (fun a m => each a (.tail _ m))
    refine ⟨(r,b)::bs,?_⟩
    intro a mem
    by_cases same : a = r
    · subst a
      exact ⟨b,List.lookup_cons_self,works⟩
    obtain ⟨v,found,good⟩ := ok a ((List.mem_cons.mp mem).resolve_left same)
    rw [List.lookup_cons,show (a == r) = false by simp [same]]
    exact ⟨v,found,good⟩

private theorem clear_plan {menu : List Q} {cases : List S} (ne : cases ≠ [])
    (available : menu ⊆ questions) (clear : ambiguity? reply secret menu cases = none) :
    ∃ tree, Solves reply secret questions cases menu.length tree := by
  induction menu generalizing cases with
  | nil =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?,Option.map_eq_none_iff] at clear
      refine ⟨.guess (secret s),ne,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · rfl
      · have eq := List.find?_eq_none.mp clear x m
        have same : secret x = secret s := by simpa using eq
        simp [run,same]
  | cons q qs ih =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?] at clear
      split at clear
      · rename_i all
        refine ⟨.guess (secret s),ne,?_⟩
        intro x m
        simpa [run] using (beq_iff_eq.mp (List.all_eq_true.mp all x m)).symm
      let answers := ((s::rest).map (reply q)).eraseDups
      have each (r) (m : r ∈ answers) :
          ∃ tree, Solves reply secret questions (branch reply (s::rest) q r) qs.length tree := by
        obtain ⟨x,hx,h⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
        exact ih (List.ne_nil_of_mem (a := x) (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr h⟩))
          (fun _ hq => available (.tail _ hq)) (List.findSome?_eq_none_iff.mp clear r m)
      obtain ⟨bs,ok⟩ := tabulate
        (fun r => Solves reply secret questions (branch reply (s::rest) q r) qs.length) answers each
      refine ⟨.ask q bs,ne,?_⟩
      intro x m
      obtain ⟨tree,look,works⟩ := ok (reply q x)
        (List.mem_eraseDups.mpr (List.mem_map_of_mem m))
      rw [List.length_cons,run,ite_eq_left (available (List.mem_cons_self ..)),look]
      exact works.2 x (List.mem_filter.mpr ⟨m,by simp⟩)

/-- With no spending or depth cap, identical replies for different secrets
are the only obstruction on a nonempty set of scenarios. -/
theorem ambiguity_none_iff {cases : List S} (ne : cases ≠ []) :
    ambiguity? reply secret questions cases = none ↔
      ∃ n tree, Solves reply secret questions cases n tree := by
  constructor
  · exact fun clear => ⟨questions.length,clear_plan reply secret questions ne (List.Subset.refl _) clear⟩
  · rintro ⟨n,tree,ok⟩
    have free := (solvesWith_free_iff reply secret questions cases n tree).mpr ok
    have clear := SolvesWith.clear reply secret questions (fun _ => 0) free
    rw [List.filter_eq_self.mpr (by simp)] at clear
    exact clear

end Gamelib.Inquiry
