import Gamelib.Time.Spacetime.Order
import Gamelib.Simulation.ReceiptBook
import Gamelib.Time.Schedule.Window
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

/-- Play ends at the exclusive stop. Grace extends only the receipt deadline. -/
structure Season where
  play : Window
  grace : Nat := 0
  deriving Repr

namespace Season
variable {K A V : Type} (season : Season)

def deadline := season.play.stop + season.grace

/-- The outer timestamp records receipt. Verification supplies the finish time. -/
def validate (verify : K → A → Option (Timed Nat V)) (key : K) (arrival : Timed Nat A) :
    Option V := do
  let result ← verify key arrival.event
  if season.play.active result.atTime && result.atTime ≤ arrival.atTime &&
      arrival.atTime < season.deadline then some result.event else none

theorem validate_iff (verify : K → A → Option (Timed Nat V)) (key : K)
    (arrival : Timed Nat A) (v : V) :
    season.validate verify key arrival = some v ↔
      ∃ finish, verify key arrival.event = some ⟨finish,v⟩ ∧
        season.play.start ≤ finish ∧ finish < season.play.stop ∧
        finish ≤ arrival.atTime ∧ arrival.atTime < season.deadline := by
  cases h : verify key arrival.event with
  | none => simp [validate,h]
  | some result =>
    cases result
    simp [validate,h,Window.active]
    grind

variable [DecidableEq K] [Hashable K] (verify : K → A → Option (Timed Nat V))

private def requests (log : Timeline Nat (K × A)) :=
  log.map fun entry => (entry.event.1,Timed.mk entry.atTime entry.event.2)

/-- Read through now, in receipt order. Input order breaks equal-time ties. -/
def accepted (now : Nat) (log : Timeline Nat (K × A)) :=
  let visible := log.filter fun entry => entry.atTime ≤ now && entry.atTime < season.deadline
  ({} : ReceiptBook K V).fresh (season.validate verify)
    (requests (visible.mergeSort Timed.noLater))

/-- Only a closed season can supply results for settlement. -/
def settle (now : Nat) (log : Timeline Nat (K × A)) :=
  if season.deadline ≤ now then some (season.accepted verify now log) else none

theorem settle_iff (now : Nat) (log : Timeline Nat (K × A)) (results : List (K × V)) :
    season.settle verify now log = some results ↔
    season.deadline ≤ now ∧ season.accepted verify now log = results := by
  simp [settle]

theorem unique (now : Nat) (log : Timeline Nat (K × A)) :
    ((season.accepted verify now log).map Prod.fst).Nodup :=
  ReceiptBook.fresh_nodup _ _ _

/-- Each key contributes its first valid submission in the visible receipt log. -/
theorem mem_accepted (now : Nat) (log : Timeline Nat (K × A)) (k : K) (v : V) :
    (k,v) ∈ season.accepted verify now log ↔
      (((log.filter fun e => e.atTime ≤ now && e.atTime < season.deadline).mergeSort
        Timed.noLater).findSome? fun e =>
          if e.event.1 = k then season.validate verify e.event.1 ⟨e.atTime,e.event.2⟩ else none)
        = some v := by
  simp only [accepted,ReceiptBook.mem_fresh,ReceiptBook.lookup_run]
  simp [ReceiptBook.lookup,
    requests,List.findSome?_map,Function.comp_def,Option.or]

/-- Reading further into a fixed log cannot revise an accepted request. -/
theorem accepted_prefix (log : Timeline Nat (K × A)) {a b : Nat} (le : a ≤ b) :
    season.accepted verify a log <+: season.accepted verify b log := by
  let visible := log.filter fun entry => entry.atTime ≤ b && entry.atTime < season.deadline
  have earlier : visible.filter (fun entry => entry.atTime ≤ a) =
      log.filter (fun entry => entry.atTime ≤ a && entry.atTime < season.deadline) := by
    unfold visible
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold accepted
  dsimp only
  rw [Timed.sort_split a visible,earlier]
  unfold requests
  rw [List.map_append,ReceiptBook.fresh_append]
  exact ⟨_,rfl⟩

/-- Later receipts cannot change settlement, even if their payloads describe
earlier play or reuse a previously accepted key. -/
theorem settled_stable {now later : Nat} (closed : season.deadline ≤ now) (le : now ≤ later)
    (log extra : Timeline Nat (K × A))
    (late : ∀ e ∈ extra, season.deadline ≤ e.atTime) :
    season.settle verify later (log ++ extra) = season.settle verify now log := by
  have empty : extra.filter (fun e => e.atTime ≤ later && e.atTime < season.deadline) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    have := late e mem
    simp
    omega
  have same : log.filter (fun e => e.atTime ≤ later && e.atTime < season.deadline) =
      log.filter (fun e => e.atTime ≤ now && e.atTime < season.deadline) := by
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  simp only [settle,ite_eq_left closed,ite_eq_left (Nat.le_trans closed le),
    accepted,List.filter_append,empty,List.append_nil,same]

/-- Incremental results for one season and verifier. The raw log is unnecessary
after each batch. The reversed list keeps appends independent of prior results. -/
structure Ledger (s : Season) (check : K → A → Option (Timed Nat V)) where
  private mk ::
  clock : Nat
  book : ReceiptBook K V
  private rev : List (K × V)

def beginLedger : Ledger season verify := ⟨0,{},[]⟩

namespace Ledger

inductive Refusal where
  | backdated
  | closed
  deriving DecidableEq, Repr

variable {season : Season} {verify : K → A → Option (Timed Nat V)}
  (l : Ledger season verify)

def results := l.rev.reverse

def settlement := if season.deadline ≤ l.clock then some l.results else none

/-- Stamp a batch with a trusted receipt tick. At the deadline, freeze the
ledger even if the batch is nonempty. An empty batch advances time alone. -/
def ingest (now : Nat) (batch : List (K × A)) :
    Ledger season verify × Except Refusal (List (ReceiptBook.Event K V)) :=
  if season.deadline ≤ l.clock then (l,.error .closed)
  else if now < l.clock then (l,.error .backdated)
  else if season.deadline ≤ now then ({l with clock := now},.error .closed)
  else
    let arrivals := batch.map fun x => (x.1,Timed.mk now x.2)
    let out := l.book.run (season.validate verify) arrivals
    let fresh := out.signals.filterMap ReceiptBook.Event.fresh
    (⟨now,out.state,fresh.reverseAux l.rev⟩,.ok out.signals)

theorem frozen (closed : season.deadline ≤ l.clock) (now : Nat) (batch : List (K × A)) :
    l.ingest now batch = (l,.error .closed) := by
  simp [ingest,closed]

theorem backdated {now : Nat} (openNow : l.clock < season.deadline) (old : now < l.clock)
    (batch : List (K × A)) : l.ingest now batch = (l,.error .backdated) := by
  simp [ingest,Nat.not_le.mpr openNow,old]

theorem close {now : Nat} (past : season.deadline ≤ now) (batch : List (K × A)) :
    (l.ingest now batch).1.settlement = some l.results := by
  unfold ingest
  split
  · rename_i h
    simp [settlement,h]
  · rename_i h
    simp [Nat.not_lt.mpr (show l.clock ≤ now by omega),past,settlement,results]

/-- Relate the retained state to the chronological batches admitted so far.
This predicate is for proofs and stores no log in the ledger. -/
def Tracks (log : Timeline Nat (K × A)) : Prop :=
  log.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧
  (∀ e ∈ log, e.atTime ≤ l.clock ∧ e.atTime < season.deadline) ∧
  l.book = (({} : ReceiptBook K V).run (season.validate verify) (requests log)).state ∧
  l.results = ({} : ReceiptBook K V).fresh (season.validate verify) (requests log)

theorem initial : (season.beginLedger verify).Tracks [] :=
  ⟨.nil,by simp,rfl,rfl⟩

theorem results_eq {log : Timeline Nat (K × A)} (tracked : l.Tracks log) :
    l.results = season.accepted verify l.clock log := by
  have visible : log.filter (fun e => e.atTime ≤ l.clock && e.atTime < season.deadline) = log :=
    List.filter_eq_self.mpr fun e mem => by simp [(tracked.2.1 e mem).1,(tracked.2.1 e mem).2]
  have sorted : log.mergeSort Timed.noLater = log :=
    List.mergeSort_of_pairwise (tracked.1.imp (fun h => decide_eq_true h))
  simp only [accepted,visible,sorted,tracked.2.2.2]

theorem settlement_eq {log : Timeline Nat (K × A)} (tracked : l.Tracks log) :
    l.settlement = season.settle verify l.clock log := by
  simp only [settlement,settle,l.results_eq tracked]

/-- Extend the reference log only for batches the worker admitted. -/
theorem tracks_ingest {log : Timeline Nat (K × A)} (tracked : l.Tracks log)
    (now : Nat) (batch : List (K × A)) :
    (l.ingest now batch).1.Tracks
      (if l.clock ≤ now ∧ now < season.deadline then
        log ++ batch.map (Timed.mk now) else log) := by
  unfold ingest
  split
  · rename_i closed
    rw [ite_eq_right (by omega)]
    exact tracked
  split
  · rename_i old
    rw [ite_eq_right (by omega)]
    exact tracked
  split
  · rename_i late
    rw [ite_eq_right (by omega)]
    refine ⟨tracked.1,?_,tracked.2.2⟩
    intro e mem
    obtain ⟨le,lt⟩ := tracked.2.1 e mem
    exact ⟨Nat.le_trans (Nat.le_of_lt lt) late,lt⟩
  · rename_i _ old late
    have le := Nat.le_of_not_lt old
    have lt := Nat.lt_of_not_le late
    rw [ite_eq_left ⟨le,lt⟩]
    refine ⟨List.pairwise_append.mpr ⟨tracked.1,?_,?_⟩,?_,?_,?_⟩
    · simp [List.pairwise_map]
      induction batch <;> simp_all
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.le_trans (tracked.2.1 a ha).1 le
    · intro e mem
      rcases List.mem_append.mp mem with h | h
      · exact ⟨Nat.le_trans (tracked.2.1 e h).1 le,(tracked.2.1 e h).2⟩
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        exact ⟨Nat.le_refl _,lt⟩
    · simp only [requests,List.map_append,List.map_map,Function.comp_def,ReceiptBook.run_append,
        tracked.2.2.1]
    · simp only [requests,List.map_append,List.map_map,Function.comp_def,ReceiptBook.fresh_append,
        results,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
      have eq := tracked.2.2.2
      unfold results at eq
      rw [eq,tracked.2.2.1]
      rfl

/-- Advance the clock without submissions. Past ticks and frozen ledgers are unchanged. -/
def advance (now : Nat) := (l.ingest now []).1

theorem advance_eq (now : Nat) :
    l.advance now = if season.deadline ≤ l.clock then l
      else {l with clock := max l.clock now} := by
  unfold advance ingest
  by_cases closed : season.deadline ≤ l.clock
  · simp [closed]
  by_cases old : now < l.clock
  · simp [closed,old,Nat.max_eq_left (Nat.le_of_lt old)]
  simp only [ite_eq_right closed,ite_eq_right old,Nat.max_eq_right (Nat.le_of_not_lt old)]
  split <;> rfl

theorem advance_tracks {log : Timeline Nat (K × A)} (tracked : l.Tracks log) (now : Nat) :
    (l.advance now).Tracks log := by
  simpa [advance] using l.tracks_ingest tracked now []

end Ledger
end Season
end Gamelib
