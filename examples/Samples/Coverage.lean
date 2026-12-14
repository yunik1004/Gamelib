import Samples.Showcase
open Gamelib (Rulebook Change)
open Samples Showcase

def okState {S E : Type} (run : Except (Nat × List String) (Change S E)) : Option S :=
  match run with | .ok c => some c.state | .error _ => none

def events {S E : Type} (run : Except (Nat × List String) (Change S E)) : List E :=
  match run with | .ok c => c.signals | .error _ => []

#guard events (song.replay performance { muted := true }) == [.hit,.hit,.late]
#guard Rhythm.judge song.content 1 .press ⟨some 625,true⟩ == .hit
#guard Rhythm.judge song.content 1 .press ⟨some 374,true⟩ == .early
#guard Rhythm.judge song.content 1 .rest ⟨some 550,true⟩ == .miss
#guard (okState (song.replay (performance ++ performance))).isNone
#guard (okState ({ song with responses := [] }.replay performance)).isNone
#guard (okState ({ song with content.pass := 4 }.replay [])).isNone
#guard (okState (circuit.replay ["결승"])).isNone
#guard events (circuit.replay (List.replicate 3 circuit.content.order).flatten) == [1,2,3]
#guard (okState (mystery.replay [1])).isNone
#guard ((okState (mystery.replay [0,1])).map (·.facts)) == some ["합의"]
#guard (mediate.take ⟨2,"도서관",["기록"],1⟩).isNone
#guard (mediate.take ⟨1,"도서관",[],1⟩).isNone
#guard (mediate.take ⟨1,"도서관",["기록"],0⟩).isNone
#guard (okState (window.replay [(3,true),(3,false)])).isNone
#guard okState (window.replay [(1,true),(20,false)]) == some ⟨some 20,1⟩
#guard events (dispatch.replay [parcel,parcel]) == ["C","대기"]
#guard (parcel.assign 10 [⟨"C","항구","시장",[],10,3,3,true⟩]).isNone
#guard ((parcel.assign 9 roads).map (·.id)) == some "A"

def ball : Possession Nat := ⟨none,⟨[1,2],[3]⟩⟩
#guard ((ball.catchBall 1 100 240 140).map (·.team.active)) == some [3,1,2]
#guard (ball.catchBall 1 100 241 140).isNone
#guard (ball.catchBall 3 100 120 140).isNone
def flags : ControlPointGoal := { required := 4, duration := 10 }
#guard flags.advance (flags.advance {} 4 7) 3 3 == {}
#guard !flags.won (flags.advance {} 4 10) 4 false
#guard flags.won (flags.advance {} 4 10) 4 true
#guard Jump.pos2 ⟨0,0,3,12,18⟩ 1 == (6,6)
#guard Platform.land ⟨0,3,1⟩ ⟨1,2,0,-2⟩ ⟨1,0,0,-2⟩
#guard (Recipe.apply ⟨["철","철"],["부품"]⟩ ["철"]).isNone
#guard Recipe.apply ⟨["철","철"],["부품"]⟩ ["철","철"] == some ["부품"]
#guard !present [⟨1,"강당",2,4⟩] 1 "강당" 4
#guard Policy.choose ⟨fun _ => [1,3,2],fun _ n => Int.ofNat n⟩ () == some 3
#guard (Save.restore ⟨1,42,3⟩ 2 (· > 0)).isNone
#guard pick [⟨"A",2⟩,⟨"B",1⟩] 2 == some "B"
#guard pick [⟨"A",2⟩,⟨"B",1⟩] 3 == none
#guard ((Deck.draw ⟨[1,2],[],[]⟩ >>= fun d => d.play 0).map (·.discard)) == some [1]
def roundStart : Session Nat (List Nat) := ⟨[1,2],0,[]⟩
def submit (cs : List (Command Nat Nat)) :=
  roundStart.commit cs (fun _ xs => some (xs.map Prod.snd))
#guard ((submit [⟨2,0,9⟩,⟨1,0,7⟩]).map (·.state)) == some [7,9]
#guard (submit [⟨1,0,9⟩,⟨1,0,7⟩]).isNone
#guard (submit [⟨1,0,9⟩,⟨2,1,7⟩]).isNone

def hud : Resources where
  catalog := [{ key := "bell", kind := .sound, direction := "짧고 맑은 종소리" }]
  flow := ⟨"무대",[⟨"무대",[]⟩]⟩
  layouts := [⟨"무대",320,180,[⟨"판정",0,0,120,24,"result",none⟩]⟩]
  locales := ["ko","en"]
  translate := fun lang key => if key == "result" then some (if lang == "ko" then "판정" else "Result") else none
#guard hud.valid
#guard !({ hud with translate := fun _ _ => none }.valid)
#guard !({ hud with layouts := [⟨"무대",10,10,[⟨"판정",0,0,120,24,"result",none⟩]⟩] }.valid)
#guard (song.cues {} .hit).all fun (_, cue) => hud.supports cue
#guard !hud.supports (.vfx "bell" .silver 1 40)

def grid : Board 3 3 String := fun _ => none
def placed := Board.place grid (0,0) "공방"
#guard (placed.bind fun b => Board.place b (0,0) "창고").isNone
#guard (placed.bind fun b => Board.move b (fun _ _ _ => true) (0,0) (1,0)).bind
  (fun b => b (1,0)) == some "공방"
def shelf : Rack Bool String := ⟨none, fun i => if i then some "표찰" else none⟩
#guard (shelf.transfer true >>= fun r => r.hand) == some "표찰"
#guard (shelf.transfer true >>= fun r => r.transfer false >>= fun t => t.slots false) == some "표찰"
#guard Ledger.settle ⟨5,0⟩ 2 10 == ⟨0,3⟩
#guard Ledger.settle ⟨0,3⟩ 9 1 == ⟨5,0⟩
#guard Senses.observe ⟨5,8,3⟩ .unaware 4 0 false == .unaware
#guard Senses.observe ⟨5,8,3⟩ .unaware 4 8 false == .investigate 3
#guard Senses.observe ⟨5,8,3⟩ .unaware 4 0 true == .tracking
#guard (Turn.mk (n := 2) #v["이동","대기"]).choices.size == 2

-- Trust never decreases for any visit date or outcome.
def observation : Rulebook Visit Visit where
  possible := fun before after => ∃ day success, before.record day success = some after
  obligations := [("신뢰 비감소", fun before after => before.trust ≤ after.trust)]
  review := ["방문을 건너뛰어도 부담이 없는가?"]

theorem observation_valid (v : Visit) : observation.Valid v := by
  constructor
  · refine ⟨⟨some (v.lastDay.getD 0 + 1), v.trust⟩, v.lastDay.getD 0 + 1, false, ?_⟩
    cases h : v.lastDay <;> simp [Visit.record, h, guard]
  · rintro after ⟨day, success, h⟩ rule hr
    simp [observation] at hr
    subst rule
    simp [Visit.record, guard] at h
    split at h
    · simp at h
      subst after
      exact Nat.le_add_right _ _
    · contradiction
