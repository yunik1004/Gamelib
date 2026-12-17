import Gamelib.Verification.Balance.Cash
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Basic

namespace Gamelib

inductive CashResult (A : Type) where
  | bounded (ceiling : Int) (path : List A)
  | gain (setup cycle : List A)
  | stateLimit
  | negativeCash
  | invalidCertificate
  deriving DecidableEq, Repr

namespace System
variable {S A : Type} (m : System S A Int)

private theorem closing_any (cash : Int) (xs : List Int) (test : Int → Bool) :
    (Budget.closing? cash xs).any test = (Budget.required xs ≤ cash && test (cash + xs.sum)) := by
  rw [Budget.closing_eq]
  split <;> simp_all <;> grind

/-- A funded setup followed by a repeatable, solvent loop with a positive net gain. -/
def gainLoop [DecidableEq S] (cash : Int) (setup cycle : List A) : Bool :=
  (m.replay setup).any fun before =>
    Budget.required before.signals ≤ cash &&
    (m.runFrom before.state cycle).any fun after =>
      after.state == before.state && Budget.required after.signals ≤ cash + before.signals.sum &&
      0 < after.signals.sum

private def gainLoopTR [DecidableEq S] (cash : Int) (setup cycle : List A) : Bool :=
  (m.replay setup).any fun before =>
    (Budget.closing? cash before.signals).any fun available =>
    (m.runFrom before.state cycle).any fun after =>
      after.state == before.state &&
        (Budget.closing? available after.signals).any (fun balance => available < balance)

@[csimp] private theorem gainLoop_eq : @gainLoop = @gainLoopTR := by
  funext S A m _ cash setup cycle
  have gain (x y : Int) : x < x + y ↔ 0 < y := by omega
  simp [gainLoop,gainLoopTR,closing_any,gain,Bool.and_assoc]

theorem gainLoop_sound [DecidableEq S] {cash : Int} {setup cycle : List A}
    (h : m.gainLoop cash setup cycle) :
    ∃ s initial gain, 0 ≤ initial ∧ 0 < gain ∧ ∀ n : Nat, ∃ ds,
      m.replay (setup ++ repeatInputs cycle n) = some ⟨s,ds⟩ ∧
      Budget.solvent cash ds ∧ cash + ds.sum = initial + n * gain := by
  cases first : m.replay setup with
  | none => simp [gainLoop,first] at h
  | some before =>
    cases loop : m.runFrom before.state cycle with
    | none => simp [gainLoop,first,loop] at h
    | some after =>
      simp [gainLoop,first,loop] at h
      obtain ⟨funded,⟨same,cost⟩,gain⟩ := h
      have base := (Budget.solvent_iff ..).mpr funded
      have can := (Budget.solvent_iff ..).mpr cost
      have nonneg : 0 ≤ cash + before.signals.sum := by
        cases eq : after.signals <;> rw [eq] at can <;> simp [Budget.solvent] at can <;> omega
      refine ⟨before.state,cash + before.signals.sum,after.signals.sum,nonneg,gain,fun n => ?_⟩
      have back : m.runFrom before.state cycle = some ⟨before.state,after.signals⟩ := by
        rw [loop,← same]
      obtain ⟨run,total⟩ := m.repeat_exact back n
      refine ⟨before.signals ++ repeatInputs after.signals n,?_,?_,?_⟩
      · unfold replay at *
        simp [run_append,first,run]
      · exact (Budget.solvent_append ..).mpr
          ⟨base,Budget.solvent_repeat _ _ can (by omega) n⟩
      · simp [total,Int.add_assoc]

theorem opportunity_sound [DecidableEq S] {choices : List A} {cash : Int}
    {setupLimit cycleLimit : Nat} {setup loop : Trace S A Int}
    (h : m.opportunity choices setupLimit cycleLimit cash = some (setup,loop)) :
    m.gainLoop cash setup.actions loop.actions := by
  unfold opportunity at h
  dsimp only at h
  generalize search : m.counterexample choices setupLimit _ = result at h
  cases result with
  | none => simp at h
  | some t =>
    have first := (m.counterexample_sound search).1
    simp only [Option.bind_some] at h
    split at h
    · rename_i funded
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨l,hit,eq⟩ := h
      cases eq
      obtain ⟨run,profit⟩ := counterexample_sound _ hit
      simp at profit
      rw [replay_from] at run
      simp [gainLoop,first,run,funded,profit.1.1,profit.1.2,profit.2]
    · simp at h

variable [DecidableEq S] [Hashable S]

/-- Check upper balances at action boundaries. A transition feasible at a
smaller balance is also feasible at the recorded upper balance. -/
def cashBound (choices : List A) (cash ceiling : Int) (upper : Std.HashMap S Int) :=
  upper[m.initial]?.any (cash ≤ ·) && upper.toList.all fun (s,limit) =>
    limit ≤ ceiling && choices.all fun a => (m.step s a).all fun out =>
      limit < Budget.required out.signals ||
        upper[out.state]?.any (limit + out.signals.sum ≤ ·)

private def cashBoundTR (choices : List A) (cash ceiling : Int) (upper : Std.HashMap S Int) :=
  upper[m.initial]?.any (cash ≤ ·) && upper.toList.all fun (s,limit) =>
    limit ≤ ceiling && choices.all fun a => (m.step s a).all fun out =>
      (Budget.closing? limit out.signals).all fun balance => upper[out.state]?.any (balance ≤ ·)

@[csimp] private theorem cashBound_eq : @cashBound = @cashBoundTR := by
  funext S A m _ _ choices cash ceiling upper
  have all (cap : Int) (xs : List Int) (test : Int → Bool) :
      (Budget.closing? cap xs).all test = (cap < Budget.required xs || test (cap + xs.sum)) := by
    rw [Budget.closing_eq]
    split <;> simp_all <;> grind
  simp only [cashBound,cashBoundTR,all]

private theorem cashBound_run {choices : List A} {cash ceiling : Int} {upper : Std.HashMap S Int}
    (checked : m.cashBound choices cash ceiling upper)
    {s : S} {initial cap : Int} (mem : upper[s]? = some cap) (le : initial ≤ cap)
    {xs : List A} (allowed : ∀ a ∈ xs, a ∈ choices)
    {out : Change S Int} (run : m.runFrom s xs = some out)
    (funded : Budget.solvent initial out.signals) : initial + out.signals.sum ≤ ceiling := by
  induction xs generalizing s out initial cap with
  | nil =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,cap)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem)
    simp [runFrom] at run
    subst out
    simpa using Int.le_trans le (of_decide_eq_true (Bool.and_eq_true_iff.mp row).1)
  | cons a xs ih =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,cap)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem)
    have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 a (allowed a (by simp))
    obtain ⟨c,rest,step,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    obtain ⟨paid,next⟩ := (Budget.solvent_append ..).mp funded
    have cost := (Budget.solvent_iff ..).mp paid
    have feasible : ¬cap < Budget.required c.signals := by omega
    cases entry : upper[c.state]? with
    | none => simp [step,feasible,entry] at edge
    | some bound =>
      simp [step,feasible,entry] at edge
      have h := ih entry (by show initial + c.signals.sum ≤ bound; omega)
        (fun x hx => allowed x (by simp [hx])) tail next
      simpa [Int.add_assoc] using h

theorem cashBound_sound {choices : List A} {cash ceiling : Int} {upper : Std.HashMap S Int}
    (checked : m.cashBound choices cash ceiling upper)
    {xs : List A} (allowed : ∀ a ∈ xs, a ∈ choices)
    {out : Change S Int} (run : m.replay xs = some out)
    (funded : Budget.solvent cash out.signals) : cash + out.signals.sum ≤ ceiling := by
  have start := (Bool.and_eq_true_iff.mp checked).1
  cases entry : upper[m.initial]? with
  | none => simp [entry] at start
  | some cap =>
    simp [entry] at start
    exact m.cashBound_run checked entry start allowed run funded

private inductive CashSearch (S A : Type) [DecidableEq S] [Hashable S] where
  | settled (upper : Std.HashMap S Int) (peak : Int) (path : List A)
  | cycle (setup loop : List A)
  | exhausted

/-- Keep the best funded balance at each state. A strict improvement on a
state in the same history closes a positive cycle. Paths share reversed tails. -/
private def searchCash (choices : List A) (cash : Int) (limit : Nat) :
    CashSearch S A := Id.run do
  if limit == 0 then return .exhausted
  let mut best := (∅ : Std.HashMap S Int).insert m.initial cash
  let mut peak := cash
  let mut witness := []
  let mut layer : Array (S × Int × List (S × A)) := #[(m.initial,cash,[])]
  for _ in [:limit] do
    let mut next := #[]
    let mut fresh : Std.HashSet S := ∅
    for (s,available,path) in layer do
      for a in choices do
        let some c := m.step s a | continue
        let some balance := Budget.closing? available c.signals | continue
        let longer := (s,a)::path
        match best[c.state]? with
        | none =>
          if best.size ≥ limit then return .exhausted
          fresh := fresh.insert c.state
        | some prior =>
          if balance ≤ prior then continue
          -- A state first discovered in this layer cannot occur in an earlier prefix.
          unless fresh.contains c.state do
            let (segment,rest) := longer.span (fun entry => entry.1 != c.state)
            if let first::setup := rest then
              let loop := (segment ++ [first]).reverse.map Prod.snd
              return .cycle (setup.reverse.map Prod.snd) loop
        if peak < balance then
          peak := balance
          witness := longer
        best := best.insert c.state balance
        next := next.push (c.state,balance,longer)
    if next.isEmpty then return .settled best peak (witness.reverse.map Prod.snd)
    layer := next.filter fun (s,balance,_) => best[s]? == some balance
  return .exhausted

/-- Search for unbounded cash without a preset setup or loop length. The limit
counts distinct states including the initial state. Cash affects only solvency. -/
def auditCash [DecidableEq A] (choices : List A) (cash : Int) (stateLimit : Nat) :
    CashResult A :=
  if cash < 0 then .negativeCash else
    match m.searchCash choices cash stateLimit with
    | .exhausted => .stateLimit
    | .cycle setup loop =>
      if setup.all choices.contains && loop.all choices.contains && m.gainLoop cash setup loop
      then .gain setup loop else .invalidCertificate
    | .settled upper ceiling path =>
      if m.cashBound choices cash ceiling upper && path.all choices.contains &&
          (m.replay path).any (fun out => (Budget.closing? cash out.signals).any (· == ceiling))
      then .bounded ceiling path else .invalidCertificate

theorem auditCash_bounded [DecidableEq A] {choices path : List A} {cash ceiling : Int} {limit : Nat}
    (h : m.auditCash choices cash limit = .bounded ceiling path)
    {xs : List A} (allowed : ∀ a ∈ xs, a ∈ choices)
    {out : Change S Int} (run : m.replay xs = some out)
    (funded : Budget.solvent cash out.signals) : cash + out.signals.sum ≤ ceiling := by
  unfold auditCash at h
  split at h
  · contradiction
  split at h
  · contradiction
  · split at h <;> contradiction
  · split at h
    · rename_i checked
      cases h
      simp only [Bool.and_eq_true] at checked
      exact m.cashBound_sound checked.1.1 allowed run funded
    · contradiction

theorem auditCash_peak [DecidableEq A] {choices path : List A} {cash ceiling : Int} {limit : Nat}
    (h : m.auditCash choices cash limit = .bounded ceiling path) :
    (∀ a ∈ path, a ∈ choices) ∧ ∃ out, m.replay path = some out ∧
      Budget.solvent cash out.signals ∧ cash + out.signals.sum = ceiling := by
  unfold auditCash at h
  split at h
  · contradiction
  split at h
  · contradiction
  · split at h <;> contradiction
  · split at h
    · rename_i checked
      cases h
      simp [closing_any,Option.any_eq_true] at checked
      simpa [Budget.solvent_iff] using And.intro checked.1.2 checked.2
    · contradiction

theorem auditCash_gain [DecidableEq A] {choices setup cycle : List A} {cash : Int} {limit : Nat}
    (h : m.auditCash choices cash limit = .gain setup cycle) :
    (∀ a ∈ setup, a ∈ choices) ∧ (∀ a ∈ cycle, a ∈ choices) ∧ m.gainLoop cash setup cycle := by
  unfold auditCash at h
  split at h
  · contradiction
  split at h
  · contradiction
  · split at h
    · rename_i checked
      cases h
      simpa [and_assoc] using checked
    · contradiction
  · split at h <;> contradiction

theorem auditCash_unbounded [DecidableEq A] {choices setup cycle : List A} {cash : Int}
    {limit : Nat} (h : m.auditCash choices cash limit = .gain setup cycle) (ceiling : Int) :
    ∃ xs out, (∀ a ∈ xs, a ∈ choices) ∧ m.replay xs = some out ∧
      Budget.solvent cash out.signals ∧ ceiling < cash + out.signals.sum := by
  obtain ⟨first,loop,good⟩ := m.auditCash_gain h
  obtain ⟨s,initial,gain,nonneg,positive,repeats⟩ := m.gainLoop_sound good
  have allowed (n : Nat) : ∀ a ∈ repeatInputs cycle n, a ∈ choices := by
    induction n with
    | zero => simp [repeatInputs]
    | succ n ih =>
      intro a ha
      rw [repeatInputs,List.mem_append] at ha
      exact ha.elim (loop a) (ih a)
  let n := ceiling.toNat + 1
  obtain ⟨ds,run,paid,total⟩ := repeats n
  refine ⟨_,⟨s,ds⟩,?_,run,paid,?_⟩
  · exact fun a ha => (List.mem_append.mp ha).elim (first a) (allowed n a)
  · have le := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ gain) (Int.natCast_nonneg n)
    simp only [Int.mul_one] at le
    change ceiling < cash + ds.sum
    unfold n at *
    omega

end System
end Gamelib
