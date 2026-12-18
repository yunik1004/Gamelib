import Gamelib.Simulation.StreamRecovery

namespace GamelibTest.StreamRecovery
open Gamelib Gamelib.LagCompensation

private def cursor : StreamRecovery := ⟨3,none⟩
private def send (c : StreamRecovery) (now serial tick : Nat) :=
  c.receive 3 (fun t => if t == 8 then none else some t)
    (fun t pass => if pass then some t else none) now (⟨serial,tick,true⟩ : Packet Bool)

private def premature := send cursor 10 4 11
#guard premature matches (⟨3,none⟩,.error .future)
#guard premature.1.timeout? 12 0 == none
#guard send premature.1 12 3 10 matches (⟨4,none⟩,.ok 10)
#guard send premature.1 11 4 11 matches (⟨3,some 11⟩,.error .gap)
#guard send cursor 10 2 11 matches (⟨3,none⟩,.error .stale)

private def gap := (send cursor 10 4 9).1
#guard gap == ⟨3,some 10⟩
#guard send gap 11 5 12 matches (⟨3,some 10⟩,.error .future)
#guard (send gap 11 5 12).1.timeout? 12 2 == some ⟨4,none⟩
#guard (send gap 11 5 11).1 == gap
#guard gap.timeout? 11 2 == none
#guard gap.timeout? 12 2 == some ⟨4,none⟩
#guard gap.timeout? 10 0 == some ⟨4,none⟩
#guard (gap.timeout? 12 2).bind (·.timeout? 20 0) == none
#guard send gap 10 3 6 matches (⟨4,none⟩,.error .expired)
#guard send gap 10 3 7 matches (⟨4,none⟩,.ok 7)
#guard send gap 10 3 8 matches (⟨3,some 10⟩,.error .missing)
#guard send gap 10 3 11 matches (⟨3,some 10⟩,.error .future)
#guard send gap 10 2 6 matches (⟨3,some 10⟩,.error .stale)
#guard send (send gap 10 3 6).1 10 4 9 matches (⟨5,none⟩,.ok 9)
#guard send (send gap 10 3 6).1 10 3 9 matches (⟨4,none⟩,.error .stale)
#guard (cursor.reconnect [⟨4,9,()⟩,⟨2,8,()⟩,⟨3,7,()⟩,⟨4,9,()⟩]).map Packet.serial == [4,3,4]

end GamelibTest.StreamRecovery
