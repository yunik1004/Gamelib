import Gamelib.Simulation.StackBag.Pickup

/-! Process a sequence of pickup offers in order, keeping one report per offer. -/

namespace Gamelib.StackBag

variable {K : Type} [DecidableEq K] (bag : StackBag K)

private abbrev Result (K : Type) := Except (Fault K) (List (K × Nat) × List Pickup)

private def runOffers (items : List (K × Nat)) (reports : List Pickup) :
    List (K × Nat) → Result K
  | [] => .ok (items,reports.reverse)
  | (k,n) :: rest =>
    match bag.applyPickup items k n with
    | .error fault => .error fault
    | .ok (out,p) => runOffers out (p :: reports) rest

/-- Process each offer against the previous result. A nonempty batch validates
the opening bag even if the first offer is zero. An empty batch leaves the
input untouched, including duplicates and any invalid rows. -/
def applyPickups (items offers : List (K × Nat)) :
    Except (Fault K) (List (K × Nat) × List Pickup) :=
  bag.runOffers items [] offers

@[simp] theorem applyPickups_nil (items : List (K × Nat)) :
    bag.applyPickups items [] = .ok (items,[]) := rfl

private theorem reports_eq (items : List (K × Nat)) (reports : List Pickup)
    (offers : List (K × Nat)) :
    bag.runOffers items reports offers =
      (bag.applyPickups items offers).map fun (out,ps) => (out,reports.reverse ++ ps) := by
  induction offers generalizing items reports with
  | nil => simp [applyPickups,runOffers,Except.map]
  | cons offer rest ih =>
    obtain ⟨k,n⟩ := offer
    unfold applyPickups
    rw [runOffers,runOffers]
    cases h : bag.applyPickup items k n with
    | error => rfl
    | ok pair =>
      obtain ⟨out,p⟩ := pair
      simp only [ih out (p :: reports),ih out [p]]
      cases bag.applyPickups out rest <;> simp [Except.map]

/-- Split off one offer. Reports follow the same order as their offers. -/
theorem applyPickups_cons (items : List (K × Nat)) (k : K) (n : Nat)
    (rest : List (K × Nat)) :
    bag.applyPickups items ((k,n) :: rest) =
      match bag.applyPickup items k n with
      | .error fault => .error fault
      | .ok (out,p) => (bag.applyPickups out rest).map fun (ys,ps) => (ys,p :: ps) := by
  rw [applyPickups,runOffers]
  cases bag.applyPickup items k n with
  | error => rfl
  | ok pair =>
    cases pair
    simp only [reports_eq,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

/-- Splitting an offer stream at any boundary preserves the final inventory
and error. Concatenate the reports in processing order. -/
theorem applyPickups_append (items first second : List (K × Nat)) :
    bag.applyPickups items (first ++ second) =
      (bag.applyPickups items first).bind fun (out,ps) =>
        (bag.applyPickups out second).map fun (ys,qs) => (ys,ps ++ qs) := by
  induction first generalizing items with
  | nil => simp [Except.bind,Except.map]; cases bag.applyPickups items second <;> rfl
  | cons offer rest ih =>
    obtain ⟨k,n⟩ := offer
    rw [List.cons_append,applyPickups_cons,applyPickups_cons]
    cases bag.applyPickup items k n with
    | error => rfl
    | ok pair =>
      obtain ⟨out,p⟩ := pair
      simp only [ih]
      cases bag.applyPickups out rest with
      | error => rfl
      | ok pair =>
        obtain ⟨ys,ps⟩ := pair
        simp only [Except.bind,Except.map]
        cases bag.applyPickups ys second <;> rfl

/-- Each report accounts for the entire offer at the same position. -/
theorem applyPickups_conserves {items offers out : List (K × Nat)} {ps : List Pickup}
    (ok : bag.applyPickups items offers = .ok (out,ps)) :
    ps.map (fun p => p.accepted + p.leftover) = offers.map Prod.snd := by
  induction offers generalizing items ps with
  | nil => simp at ok; simp [← ok.2]
  | cons offer rest ih =>
    obtain ⟨k,n⟩ := offer
    rw [applyPickups_cons] at ok
    cases h : bag.applyPickup items k n with
    | error => rw [h] at ok; contradiction
    | ok pair =>
      obtain ⟨ys,p⟩ := pair
      have total := (bag.pickup_spec items k ((bag.applyPickup_spec items k).mp h).1).1
      rw [h] at ok
      cases tail : bag.applyPickups ys rest with
      | error => simp [tail,Except.map] at ok
      | ok pair =>
        obtain ⟨zs,qs⟩ := pair
        simp [tail,Except.map] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp [total,ih tail]

variable [Hashable K]

private def balance (stock : Exchange.Balances K) :=
  Exchange.readStock (fun _ => 0) stock

-- After the first pickup there are no empty rows. Only positive additions
-- can reserve a position in the final output.
private def record (added : List (K × Nat)) (k : K) (n : Nat) :=
  if n = 0 then added else (k,n) :: added

private def splitOffer (held cap used n : Nat) : Pickup :=
  let room := (bag.slots - used + stacks cap held) * cap - held
  ⟨min room n,n - room⟩

private def collect (initial added : List (K × Nat)) (reports : List Pickup)
    (stock : Exchange.Balances K) (used : Nat) : List (K × Nat) → List (K × Nat) × List Pickup
  | [] => (packIndexed (initial ++ added.reverse),reports.reverse)
  | (k,n) :: rest =>
    let held := balance stock k
    let cap := bag.limit k
    let old := stacks cap held
    let p := bag.splitOffer held cap used n
    let total := held + p.accepted
    collect initial (record added k p.accepted) (p :: reports) (stock.insert k total)
      (used - old + stacks cap total) rest

/-- Keep an indexed balance and occupied slot count between offers. The first
offer fixes the positions of any opening zero rows. Pack the later additions
once at the end, preserving order and all zero-acceptance reports. -/
def applyPickupsIndexed (items : List (K × Nat)) :
    List (K × Nat) → Except (Fault K) (List (K × Nat) × List Pickup)
  | [] => .ok (items,[])
  | (k,n) :: rest => do
    let (out,p) ← bag.applyPickupIndexed items k n
    let used ← bag.occupancyIndexed out
    return bag.collect out [] [p] (Exchange.indexAmounts out) used rest

private theorem collect_eq (initial added : List (K × Nat)) (reports : List Pickup)
    (stock : Exchange.Balances K) (used : Nat) (offers : List (K × Nat))
    (clean : ∀ row ∈ initial ++ added.reverse, 0 < row.2)
    (same : balance stock = Exchange.amount (pack (initial ++ added.reverse)))
    (valid : bag.occupancy (pack (initial ++ added.reverse)) = .ok used) :
    bag.runOffers (pack (initial ++ added.reverse)) reports offers =
      .ok (bag.collect initial added reports stock used offers) := by
  induction offers generalizing added reports stock used with
  | nil => simp [runOffers,collect,packIndexed_eq]
  | cons offer rest ih =>
    obtain ⟨k,n⟩ := offer
    let xs := initial ++ added.reverse
    let held := balance stock k
    let cap := bag.limit k
    let p := bag.splitOffer held cap used n
    let more := record added k p.accepted
    let ys := initial ++ more.reverse
    have clean' : ∀ row ∈ ys, 0 < row.2 := by
      unfold ys more record
      split
      · exact clean
      · rename_i pos
        intro row mem
        rw [List.reverse_cons,← List.append_assoc] at mem
        rcases List.mem_append.mp mem with m | m
        · exact clean _ m
        · simp only [List.mem_singleton] at m
          subst row
          exact Nat.pos_of_ne_zero pos
    have applied : bag.applyPickup (pack xs) k n = .ok (pack ys,p) := by
      apply (applyPickup_spec ..).mpr
      constructor
      · unfold pickup roomFor
        rw [show bag.occupancy (pack xs) = _ from valid]
        simp only [p,held,same,cap,splitOffer,xs]; rfl
      · unfold ys more record
        split
        · rename_i zero
          rw [zero,pack_append_zero]
        · rw [List.reverse_cons,← List.append_assoc,pack_append_positive xs k _ clean]
    obtain ⟨next,hnext⟩ := (bag.applyPickup_fits (pack xs) k applied).2
    have count := bag.applyPickup_counts (pack xs) k applied
    have update := bag.occupancy_update k p.accepted valid hnext count
    have hit : balance (stock.insert k (held + p.accepted)) = Exchange.amount (pack ys) := by
      funext j
      rw [count,← show balance stock = Exchange.amount (pack xs) from same]
      by_cases eq : k = j
      · subst j; simp [held,balance,Exchange.readStock]
      · simp [balance,Exchange.readStock,Std.HashMap.getElem?_insert,eq,Ne.symm eq]
    rw [← same] at update
    subst next
    rw [runOffers,collect,applied]
    exact ih more (p :: reports) _ _ clean' hit hnext

/-- The indexed batch agrees exactly with applying each offer in order,
including opening faults, final row order and every accepted and leftover count. -/
@[simp] theorem applyPickupsIndexed_eq (items offers : List (K × Nat)) :
    bag.applyPickupsIndexed items offers = bag.applyPickups items offers := by
  cases offers with
  | nil => rfl
  | cons offer rest =>
    obtain ⟨k,n⟩ := offer
    rw [applyPickupsIndexed,applyPickupIndexed_eq,applyPickups,runOffers]
    cases h : bag.applyPickup items k n with
    | error => rfl
    | ok result =>
      obtain ⟨out,p⟩ := result
      obtain ⟨used,valid⟩ := (bag.applyPickup_fits items k h).2
      have packed := ((bag.applyPickup_spec items k).mp h).2
      have clean : ∀ row ∈ out, 0 < row.2 := packed.symm ▸ pack_positive _
      have fixed : pack out = out := by rw [packed,pack_idempotent]
      simp only [Bind.bind,Except.bind,pure,Except.pure,occupancyIndexed_eq,valid]
      have eq := bag.collect_eq out [] [p] (Exchange.indexAmounts out) used rest
        (by simpa using clean)
        (by simp [balance,Exchange.readStock_indexAmounts,pack_count])
        (by simpa [fixed] using valid)
      simpa [fixed] using eq.symm

end Gamelib.StackBag
