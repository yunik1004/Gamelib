import Gamelib.Simulation.AttemptReplay
import Gamelib.Verification.AttemptPatch.Search

/-! Transfer seeded runs and save validation across policies with identical reachable offers. -/

namespace Gamelib.AttemptPolicy
open AttemptPlan
variable {S : Type} (old new : AttemptPolicy S) (budget limit : Nat)
variable [DecidableEq S] [Hashable S]
variable {G : Type} {size : Nat} {start : S}

/-- A clean comparison preserves every seeded run, including source failure
and the word count of each draw. The generator and starting state are shared. -/
theorem replay_eq_of_no_change (clean : old.firstChange new budget limit start = none)
    (src : TicketSource G size) (fuel : Nat) (seed : G) :
    old.replay src fuel budget limit seed start = new.replay src fuel budget limit seed start := by
  refine old.replay_congr src fuel budget limit new seed start
    (fun r => ∃ ts, old.followTickets budget limit start ts = some r) ⟨[],rfl⟩ ?_ ?_
  · rintro r ⟨ts,hit⟩
    apply (old.changeAt_eq_none new budget limit r).mp
    exact ((old.firstChange_eq_none_iff new budget limit start).mp clean ts).2 r hit
  · rintro r ⟨ts,hit⟩ step offer t s draw
    exact ⟨ts ++ [t],by simp [followTickets_snoc,hit,offer,Except.toOption,draw]⟩

/-- A replay produced before the patch can resume under the new policy
with the same result as an uninterrupted run at the higher budget. -/
theorem resume_of_no_change (clean : old.firstChange new budget limit start = none)
    (src : TicketSource G size) (fuel extra : Nat) (seed : G) :
    new.resume src extra budget limit (old.replay src fuel budget limit seed start) =
      old.replay src (fuel+extra) budget limit seed start := by
  rw [old.replay_eq_of_no_change new budget limit clean src fuel seed,
    new.resume_replay,old.replay_eq_of_no_change new budget limit clean]

/-- For arbitrary saves the two validators return the same diagnostic
or the same resumed replay. -/
theorem checkedResume_eq_of_no_change [DecidableEq G]
    (clean : old.firstChange new budget limit start = none)
    (src : TicketSource G size) (fuel extra : Nat) (seed : G) (saved : Replay G S) :
    old.checkedResume src fuel extra budget limit seed start saved =
      new.checkedResume src fuel extra budget limit seed start saved := by
  unfold checkedResume
  rw [← old.replay_eq_of_no_change new budget limit clean]
  split
  · rfl
  · rename_i ok
    rw [← (Replay.issue_eq_none _ _).mp ok,old.resume_replay,
      old.resume_of_no_change new budget limit clean]

end Gamelib.AttemptPolicy
