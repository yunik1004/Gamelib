import Samples.Genres
open Samples
namespace Showcase

/- Press or rest on each beat. Time is relative to audio onset. -/
def song : GameDesign Rhythm.Chart Rhythm.Score Rhythm.Sample Rhythm.Grade Unit where
  title := "세 번의 문답"
  intent := "화면 변화와 무관하게 소리의 박을 따라간다."
  pace := .continuous
  content := { bpm := 120, notes := [(1,.press),(2,.rest),(3,.press)], pass := 2 }
  start := fun _ => {}
  step := Rhythm.play
  result := fun c s => if s.played < c.notes.length then .playing
    else if s.hits ≥ c.pass then .winners [()] else .loss
  requirements := [⟨"박자표 오류", Rhythm.Chart.valid⟩]
  invariants := [⟨"콤보 오류", fun s => s.combo ≤ s.hits && s.hits ≤ s.played⟩]
  responses := [
    ⟨fun _ => true, 0, fun grade => .ui (if grade == .hit then "성공" else "실수") .silver 180⟩,
    ⟨(· == .hit), 0, fun _ => .sound "bell" (-5) 90⟩]
  feedbackRequired := fun _ => true

def performance : List Rhythm.Sample := [⟨some 375,true⟩,⟨none,true⟩,⟨some 1626,true⟩]

def circuit : GameDesign (Track String) Race String Nat Unit where
  title := "부두 순환전"
  intent := "순서대로 통과한 랩만 인정한다."
  pace := .continuous
  content := ⟨["다리","항구","결승"],3⟩
  start := fun _ => {}
  step := fun track s gate => do
    let next ← track.cross s gate
    return ⟨next, if next.laps > s.laps then [next.laps] else []⟩
  result := fun t s => if s.laps ≥ t.laps then .winners [()] else .playing
  requirements := [⟨"빈 코스", fun t => !t.order.isEmpty && t.laps > 0⟩]

abbrev Scene := Story String String
abbrev Branch := Choice String String

def collect : Branch where
  text := "기록을 조사한다"
  atPlace := "교실"
  destination := "도서관"
  opens := 0
  deadline := 2
  duration := 1
  adds := ["기록"]
  trustChange := 1

def mediate : Branch :=
  { collect with
    text := "증인과 조정한다"
    atPlace := "도서관"
    destination := "교실"
    requiresFacts := ["기록"]
    minimumTrust := 1
    adds := ["합의"]
    removes := ["기록"] }

def mystery : GameDesign (List Branch) Scene Nat String Unit where
  title := "종례 전의 약속"
  intent := "기한 안에 증거를 확보하고 관계에 따라 해결한다."
  pace := .turns
  content := [collect, mediate]
  start := fun _ => ⟨0,"교실",[],0⟩
  step := fun options s i => do
    let choice ← options[i]?
    let next ← choice.take s
    return ⟨next,[choice.text]⟩
  result := fun _ s => if s.facts.contains "합의" then .ending "화해"
    else if s.now ≥ 2 then .loss else .playing

def window : GameDesign Unit Visit (Nat × Bool) Bool Unit where
  title := "창가"
  intent := "방문하지 않은 날이나 실패로 신뢰가 감소하지 않는다."
  pace := .idle
  content := ()
  start := fun _ => {}
  step := fun _ v (day, success) => do
    let next ← v.record day success
    return ⟨next,[success]⟩

def parcel : Shipment String := ⟨"항구","시장",4,20⟩
def roads : List (Path String) := [
  ⟨"A","항구","시장",[],11,8,1,true⟩,
  ⟨"B","항구","시장",["역"],10,4,3,true⟩,
  ⟨"C","항구","시장",[],10,4,3,true⟩]

def dispatch : GameDesign (List (Path String)) Nat (Shipment String) String Unit where
  title := "아침 배송"
  intent := "후보 경로의 용량과 마감 시각으로 배차한다."
  pace := .asynchronous
  content := roads
  start := fun _ => 10
  step := fun paths now order => some <| match order.assign now paths with
    | none => ⟨now, ["대기"]⟩
    | some r => ⟨now + r.travel, [r.id]⟩

end Showcase
