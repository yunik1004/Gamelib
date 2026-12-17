import Gamelib.Interaction.Focus.MixedReplay
import Gamelib.Interaction.Pointer.Sampling
import Gamelib.Verification.InputParity

namespace GamelibTest.InputParity
open Gamelib

-- Both actions give identical feedback and return to the first widget.
private def game : Gamelib.System Unit Bool Nat := ⟨(),fun _ _ => some ⟨(),[4,2]⟩⟩
private def layout (swap : Bool) : Panel Nat Unit Unit Bool where
  viewport := ⟨0,0,4,1⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨2*i,0,2,1⟩,handle := fun _ _ => some (i == 1 && !swap)}

private def plan : FocusPlan Nat Unit String Bool where
  moves _ := [⟨0,"next",1⟩]
  activate _ i k := if k == "ok" then some (i == 1) else none
  restore _ _ _ _ := 0

private def atX (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,0)⟩
private def pairs (_ : Unit) (i : Nat) := [("ok",atX (2*i)),("ok",atX (2*i+1))]
private def audit (swap : Bool) (depth : Nat) :=
  ((layout swap).diagnoseInputMismatch game plan pairs 0 ["next"] depth).toOption

#guard audit false 1 == some .unreachable
#guard audit true 0 == some .cutoff
#guard audit true 1 == some (.found ["next"] ((),1)
  ⟨"ok",atX 2,.activate true 0,.activate 1 false ()⟩)
#guard (layout true).diagnoseInputMismatch game plan pairs 2 [] 0 matches .error (.unavailable 2)
#guard (layout true).firstInputMismatch game plan
    (fun _ _ => [("ok",atX 0),("ok",atX 2),("next",atX 1)]) ((),0) ==
  some ⟨"ok",atX 2,.activate false 0,.activate 1 false ()⟩
#guard (layout false).firstInputMismatch game plan (fun _ _ => [("next",atX 0)]) ((),0) ==
  some ⟨"next",atX 0,.move 1,.activate 0 false ()⟩
#guard (layout false).firstInputMismatch game plan (fun _ _ => [("ok",atX 4)]) ((),0) ==
  some ⟨"ok",atX 4,.activate false 0,.miss⟩
#guard (layout false).firstInputMismatch (E := Nat) {game with step := fun _ _ => none} plan pairs ((),0) ==
  some ⟨"ok",atX 0,.error .rejected,.rejected 0 false⟩

-- Enumerate independent bindings, enabled actions, focus, click coordinates
-- and restore destinations. Out-of-range restores invalidate the key.
private def compare : Bool := Id.run do
  for kb in [:4] do
    for mouse in [:4] do
      for allowedMask in [:4] do
        for restore in [:3] do
          let g : Gamelib.System Unit Bool Nat := {game with
            step := fun _ a =>
              if allowedMask.testBit a.toNat then some ⟨(),[4,2]⟩ else none}
          let p : Panel Nat Unit Unit Bool := {layout false with widgets := (layout false).widgets.map fun w =>
            {w with handle := fun _ _ => some (mouse.testBit w.id)}}
          let f : FocusPlan Nat Unit String Bool := {plan with
            activate := fun _ i _ => some (kb.testBit i)
            restore := fun _ _ _ _ => restore}
          for i in [:2] do
            for x in [:5] do
              let a := kb.testBit i
              let want := x / 2 == i && a == mouse.testBit i &&
                allowedMask.testBit a.toNat && restore < 2
              let actual := p.firstInputMismatch g f (fun _ _ => [("ok",atX x)]) ((),i)
              if actual.isNone != want || actual != p.compareInputs g f ((),i) "ok" (atX x) then return false
  return true

#guard compare

-- Only clicks can open the dialog. Closing it restores the second button.
private def dialog : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,6,1⟩
  widgets := [0,1,2].map fun i =>
    {id := i,frame := ⟨2*i,0,2,1⟩,visible := fun s => i != 2 || s,
     handle := fun _ _ => some (i == 1)}
private def toggle : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s a => if a == s then none else some ⟨a,if a then [1,2] else [3]⟩⟩
private def modal : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate s _ k := if s && k == "close" then some false else none
  inScope s i := !s || i == 2
  restore _ _ _ after := if after then 2 else 1
private abbrev Event := PanelInput String Unit
private def openBox : Event := .click (atX 2)
private def play (inputs : List Event) := do
  let ui ← (dialog.mixedController toggle modal 0).toOption
  let out ← ui.replay inputs
  return (out.state,out.signals)

#guard play [] == some ((false,0),[])
#guard play [openBox,.key "close",openBox,.click (atX 5)] == some ((false,1),[1,2,3,1,2,3])
#guard play [openBox,.click (atX 0)] == none
#guard ((dialog.binding.controller toggle id).step true (atX 0)).isSome
#guard play [.click (atX 0)] == none
#guard play [.click (atX 6)] == none
#guard play [openBox,.key "unknown"] == none
#guard dialog.mixedController toggle modal 2 matches .error (.unavailable 2)
#guard {dialog with widgets := dialog.widgets ++ dialog.widgets}.mixedController toggle modal 0
  matches .error .invalidPanel
#guard (dialog.mixedStep toggle {modal with restore := fun _ i _ _ => i} (false,0) openBox).isNone
#guard ((layout false).mixedStep game {plan with restore := fun _ i _ _ => i}
  ((),0) (.click (atX 3))).map (·.state.2) == some 1

-- An overlay consumes the click even if it has no active handler.
private def cover (enabled : Bool) : Panel Nat Bool Unit Bool :=
  {dialog with widgets := dialog.widgets ++
    [{id := 3,frame := ⟨2,0,1,1⟩,enabled := fun _ => enabled,
      handle := fun _ _ => if enabled then none else some true}]}
#guard ((cover false).mixedStep toggle modal (false,0) openBox).isNone
#guard ((cover true).mixedStep toggle modal (false,0) openBox).isNone
#guard ((cover false).mixedStep toggle modal (false,0) (.click (atX 3))).isSome

private def checkFailure (p : Panel Nat Bool Unit Bool) (f : FocusPlan Nat Bool String Bool)
    (accepted : List Event) (input : Event) (state : Bool × Nat) (signals : List Nat)
    (issue : MixedIssue Nat) : Bool :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
  letI : Hashable String := ⟨fun _ => 0⟩
  let inputs := accepted ++ [input,.key "unknown"]
  let results := [p.replayMixed toggle f (false,0) inputs,
    p.replayMixedIndexed toggle f (false,0) inputs]
  match p.mixedStepChecked toggle f state input with
  | .ok _ => false
  | .error why => why == issue && results.all fun result =>
    match result with
    | .ok _ => false
    | .error e => e.index == accepted.length && e.input == input && e.issue == issue &&
        e.before.state == state && e.before.signals == signals

#guard checkFailure (cover false) modal [] openBox (false,0) [] (.disabled 3)
#guard checkFailure (cover true) modal [] openBox (false,0) [] (.unbound 3)
#guard checkFailure dialog modal [] (.click (atX 0)) (false,0) [] (.rejected 0)
#guard checkFailure dialog modal [openBox] (.click (atX 0)) (true,2) [1,2] (.outsideScope 0)
#guard checkFailure dialog modal [openBox] (.key "unknown") (true,2) [1,2] (.key .unbound)
#guard checkFailure dialog modal [openBox,.key "close",openBox] (.click (atX 6))
  (true,2) [1,2,3,1,2] .miss
#guard checkFailure dialog {modal with restore := fun _ _ _ _ => 0}
  [] openBox (false,0) [] (.lostFocus 1 0)

-- The initial focus is hidden. A click opens the dialog silently and makes
-- the new movement binding available before the first key press.
private def quiet : Gamelib.System Bool Bool Nat :=
  {toggle with step := fun s a => if !s && a then some ⟨true,[]⟩ else toggle.step s a}
private def cyclePlan : FocusPlan Nat Bool String Bool :=
  {modal with moves := fun s => if s then [⟨2,"stay",2⟩,⟨2,"stay",1⟩] else []}

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  letI : Hashable String := ⟨fun _ => 0⟩
  let inputs := [openBox,.key "stay",.key "close",openBox,.click (atX 5)]
  [dialog.replayMixed quiet cyclePlan (false,2) inputs,
   dialog.replayMixedIndexed quiet cyclePlan (false,2) inputs].all fun result =>
    match result with
    | .ok out => out.state == (false,1) && out.signals == [3,3]
    | .error _ => false

#guard
  let inputs := openBox :: List.replicate 100000 (.key "stay") ++ [.key "close",.click (atX 6)]
  match dialog.replayMixedIndexed toggle cyclePlan (false,0) inputs with
  | .error e => e.index == 100002 && e.input == .click (atX 6) && e.issue == .miss &&
      e.before.state == (false,1) && e.before.signals == [1,2,3]
  | .ok _ => false

-- Try every pair of cuts, including empty chunks. Cache the closed screen before
-- the silent open, then move on the new screen using the same key.
#guard
  let f := {cyclePlan with moves := fun s =>
    if s then cyclePlan.moves s else [⟨0,"stay",1⟩]}
  let inputs : List Event := [.key "stay",openBox,.key "stay",.key "close",openBox,.click (atX 5)]
  let start := dialog.beginMixed quiet f (false,0)
  (List.range (inputs.length+1)).all fun i =>
    (List.range (inputs.length-i+1)).all fun j =>
      let chunks := [inputs.take i, (inputs.drop i).take j, inputs.drop (i+j)]
      match chunks.foldlM (fun cursor chunk => cursor.feed chunk) start with
      | .error _ => false
      | .ok cursor => cursor.position == inputs.length && cursor.current == (false,1) &&
          cursor.finish.state == cursor.current && cursor.finish.signals == [3,3]

-- A failed branch reports the accepted part of that chunk. Retrying from
-- the saved cursor starts with just the signals from earlier chunks.
#guard
  let start := dialog.beginMixed toggle modal (false,2)
  start.position == 0 && start.current == (false,2) && start.finish.signals.isEmpty &&
    match start.feed [openBox] with
    | .error _ => false
    | .ok saved =>
      match saved.feed [.key "close",openBox,.click (atX 0)], saved.feed [.click (atX 4)] with
      | .error e,.ok retry =>
        e.index == 3 && e.input == .click (atX 0) && e.issue == .outsideScope 0 &&
          e.before.state == (true,2) && e.before.signals == [1,2,3,1,2] &&
          retry.position == 2 && retry.current == (false,1) && retry.finish.signals == [1,2,3]
      | _,_ => false

#guard
  let start := dialog.beginMixed toggle modal (false,0)
  match start.feedUntil [.key "close",openBox] with
  | .error (resume,e) => e.index == 0 && e.issue == .key .unbound &&
      resume.position == 0 && resume.current == start.current && resume.finish.signals.isEmpty
  | .ok _ => false

-- Keep two inputs from the failed chunk. Replace the bad click and replay
-- its suffix without repeating the earlier open and close.
#guard
  let start := dialog.beginMixed toggle cyclePlan (false,0)
  match (start.feedUntil [openBox]).bind (fun c => c.feedUntil [.key "close"]) with
  | .error _ => false
  | .ok saved =>
    match saved.feedUntil [openBox,.key "stay",.click (atX 0),openBox] with
    | .ok _ => false
    | .error (resume,e) =>
      e.index == 4 && e.input == .click (atX 0) && e.issue == .outsideScope 0 &&
        resume.position == e.index && resume.current == (true,2) &&
        resume.finish.state == e.before.state && resume.finish.signals == [1,2,3,1,2] &&
        resume.finish.signals == e.before.signals &&
        match resume.feedUntil [.click (atX 4),openBox] with
        | .error _ => false
        | .ok repaired => repaired.position == 6 && repaired.current == (true,2) &&
            repaired.finish.signals == [1,2,3,1,2,3,1,2]

#guard
  let ids := List.range 9999
  let panel : Panel Nat Unit Unit Bool := ⟨⟨0,0,9999,1⟩,ids.map fun i =>
    {id := i,frame := ⟨i,0,1,1⟩,handle := fun _ _ => none}⟩
  let loop := {plan with moves := fun _ => ids.map fun i => ⟨i,"next",(i+1)%9999⟩}
  let start := panel.beginMixed game loop ((),17)
  let inputs : List Event := List.replicate 100000 (.key "next")
  match inputs.foldlM (fun cursor input => cursor.feed [input]) start with
  | .error _ => false
  | .ok cursor => cursor.position == 100000 && cursor.current == ((),27) &&
      cursor.finish.signals.isEmpty

private def requirements (s : Bool) (_ : Nat) :=
  if s then [("close",atX 4)] else []
private def faulty := {modal with activate := fun s _ _ => if s then some true else none}
private def search (f : FocusPlan Nat Bool String Bool) (inputs : List Event) (depth : Nat) :=
  (dialog.mixedController toggle f 0).toOption.map fun ui =>
    ui.findStateIssue (dialog.firstInputMismatch toggle f requirements) inputs depth

#guard search modal [openBox,.key "close"] 2 == some .unreachable
#guard search faulty [.key "close"] 1 == some .unreachable
#guard search faulty [openBox] 0 == some .cutoff
#guard search faulty [openBox] 1 == some (.found [openBox] (true,2)
  ⟨"close",atX 4,.error .rejected,.activate 2 false ()⟩)

-- Both buttons send the same action. Only the second restores the focus
-- that permits a key move to the third widget.
private def row (width : Nat) : RegionPanel Nat Unit Unit Bool :=
  ⟨⟨0,0,3*width,1⟩,[0,1,2].map fun i =>
    {id := i,frame := ⟨i*width,0,width,1⟩,
     fallback := fun _ => if i == 2 then none else some false}⟩
private def forward : FocusPlan Nat Unit String Bool where
  moves _ := [⟨1,"next",2⟩]
  activate _ _ _ := some false
private def verifyLast (width : Nat) (_ : Unit) (i : Nat) :=
  if i == 2 then [("ok",atX (3*width-1))] else []
private def checkRow (width : Nat) (clicks : List (Input Unit Unit Point2)) (limit : Nat) :=
  ((row width).panel.diagnoseMixedMismatch game forward (verifyLast width) 0 ["next"]
    clicks limit).toOption

#guard checkRow 2 [atX 0] 3 == some .unreachable
#guard checkRow 2 ((row 2).pointerInputs [()]) 1 == some .cutoff
#guard checkRow 2 ((row 2).panel.pointerInputs [()]) 2 ==
  some (.found [.click (atX 2),.key "next"] ((),2)
    ⟨"ok",atX 5,.activate false 2,.unbound 2⟩)
#guard checkRow 1000000 ((row 1000000).pointerInputs [()]) 2 ==
  some (.found [.click (atX 1000000),.key "next"] ((),2)
    ⟨"ok",atX 2999999,.activate false 2,.unbound 2⟩)
#guard (row 2).panel.diagnoseMixedMismatch game forward (verifyLast 2) 3 [] [] 0
  matches .error (.unavailable 3)

example {ui : Gamelib.System (Unit × Nat) Event Nat}
    (built : (row 2).panel.mixedController game forward 0 = .ok ui) :
    ui.InputCover ((row 2).panel.MixedAllowed ["next"] [()])
      (PanelInput.choices ["next"] ((row 2).pointerInputs [()])) :=
  ((row 2).pointerInputs_hitCover [()]).mixed built ["next"]

-- Compare every coordinate with both representative lists. Each mask
-- switches individual pixels between a bound click and an inert region.
private def compareSearch (mask : Nat) : Bool := Id.run do
  let view : RegionPanel Nat Unit Unit Bool :=
    {row 3 with widgets := (row 3).widgets.map fun w =>
      {w with regions := (List.range 3).map fun j =>
        let x := 3*w.id+j
        (⟨x,0,1,1⟩,fun _ => if mask.testBit x then some false else none)}}
  let searchAt := fun clicks depth =>
    (view.panel.diagnoseMixedMismatch game forward (verifyLast 3) 0 ["next"] clicks depth).toOption
  let full := (List.range 9).map atX
  for depth in [:4] do
    let expected := searchAt full depth
    if searchAt (view.pointerInputs [()]) depth != expected then return false
    if searchAt (view.panel.pointerInputs [()]) depth != expected then return false
  return true

example : (List.range 512).all compareSearch = true := by native_decide

-- Each of four pixels can send the right action, send the wrong one, be
-- unbound, or sit behind a disabled overlay.
private def surface (mask : Nat) : RegionPanel Nat Unit Unit Bool :=
  let code := fun x => mask / 4^x % 4
  ⟨⟨0,0,4,1⟩,
    {id := 0,frame := ⟨0,0,4,1⟩,regions := (List.range 4).map fun x =>
      (⟨x,0,1,1⟩,fun _ => if code x ≥ 2 then none else some (code x == 1))} ::
    (List.range 4).map fun x =>
      {id := x+1,frame := ⟨x,0,1,1⟩,visible := fun _ => code x == 3,enabled := fun _ => false}⟩

private def confirms (_ : Unit) (_ : Nat) := ["ok"]
private def inspectSurface (mask : Nat) :=
  let view := surface mask
  view.panel.firstHitIssue game plan confirms (view.pointerInputs [()]) ((),0)

#guard inspectSurface 0 == none
#guard inspectSurface 63 == none
#guard inspectSurface 255 == some (.noHit "ok")
#guard inspectSurface 64 == some (.mismatch ⟨"ok",atX 3,.activate false 0,.activate 0 true ()⟩)
#guard inspectSurface 128 == some (.mismatch ⟨"ok",atX 3,.activate false 0,.unbound 0⟩)
#guard (surface 255).panel.firstHitIssue game plan (fun _ _ => []) [] ((),0) == none
#guard (surface 0).panel.firstHitIssue game plan confirms [] ((),0) == some (.noHit "ok")
#guard (surface 0).panel.firstHitIssue game plan (fun _ _ => ["ok","bad","next"])
  [(atX 2),(atX 0)] ((),0) ==
    some (.mismatch ⟨"bad",atX 2,.error .unbound,.activate 0 false ()⟩)

private def compareSurface (mask : Nat) : Bool :=
  let code := fun x => mask / 4^x % 4
  let exposed := (List.range 4).filter fun x => code x != 3
  let want : Option (Panel.HitIssue Nat String Unit Bool) :=
    if exposed.isEmpty then some (.noHit "ok")
    else (exposed.find? fun x => code x != 0).map fun x =>
      .mismatch ⟨"ok",atX x,.activate false 0,
        if code x == 1 then .activate 0 true () else .unbound 0⟩
  let p := (surface mask).panel
  inspectSurface mask == want &&
    p.firstHitIssue game plan confirms (p.pointerInputs [()]) ((),0) == want

example : (List.range 256).all compareSurface = true := by native_decide

-- A later click on the first key takes precedence over any failure on the next key.
#guard (surface 64).panel.firstHitIssue game plan (fun _ _ => ["ok","bad"])
  [atX 0,atX 0,atX 3] ((),0) ==
    some (.mismatch ⟨"ok",atX 3,.activate false 0,.activate 0 true ()⟩)

-- Compare the full diagnostic with an independent traversal of every pair.
private def compareOrder (mask : Nat) : Bool := Id.run do
  let p := (surface mask).panel
  for clicks in [[atX 0,atX 1,atX 2,atX 3], [atX 4,atX 3,atX 3,atX 1,atX 0]] do
    let hits := clicks.filter fun i => mask / 4^i.value.1 % 4 != 3 && i.value.1 < 4
    for keys in [[], ["ok"], ["ok","ok"], ["ok","bad","next"], ["next","ok"]] do
      let want := if hits.isEmpty then keys.head?.map Panel.HitIssue.noHit else
        keys.findSome? fun k =>
          (hits.findSome? fun i => p.compareInputs game plan ((),0) k i).map Panel.HitIssue.mismatch
      if p.firstHitIssue game plan (fun _ _ => keys) clicks ((),0) != want then return false
  return true

example : (List.range 256).all compareOrder = true := by native_decide

-- This passing case would require 100 million comparisons in a nested scan.
example : (layout false).firstHitIssue game plan (fun _ _ => List.replicate 10000 "ok")
    (List.replicate 10000 (atX 0)) ((),0) = none := by native_decide

private def lastOnly (_ : Unit) (i : Nat) := if i == 2 then ["ok"] else []
private def hitReport (depth : Nat) :=
  let view := row 1000000
  let inputs := view.pointerInputs [()]
  (view.panel.mixedController game forward 0).toOption.map fun ui =>
    ui.findStateIssue (view.panel.firstHitIssue game forward lastOnly inputs)
      (PanelInput.choices ["next"] inputs) depth
#guard hitReport 1 == some .cutoff
#guard hitReport 2 == some (.found [.click (atX 1000000),.key "next"] ((),2)
  (.mismatch ⟨"ok",atX 2000000,.activate false 2,.unbound 2⟩))

-- Opening requires a secondary click. Only primary clicks should confirm.
private def twoButtons : Panel Nat Bool Bool Bool where
  viewport := ⟨0,0,2,1⟩
  widgets := [false,true].map fun s =>
    {id := s.toNat,frame := ⟨0,0,2,1⟩,visible := (· == s),
     handle := fun secondary pt =>
       if s then some (secondary || pt.1 == 1) else if secondary then some true else none}
private def switchPlan : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate _ _ _ := some false
  restore _ _ _ s := s.toNat
private def dual (setup : List Bool) :=
  let inspect := twoButtons.firstHitIssue toggle switchPlan
    (fun s _ => if s then ["confirm"] else []) (twoButtons.pointerInputs [false])
  (twoButtons.mixedController toggle switchPlan 0).toOption.map fun ui =>
    ui.findStateIssue inspect (PanelInput.choices [] (twoButtons.pointerInputs setup)) 1

#guard dual [false] == some .unreachable
#guard dual [true] == some (.found [.click ⟨(),true,(0,0)⟩] (true,1)
  (.mismatch ⟨"confirm",⟨(),false,(1,0)⟩,.activate false 0,.rejected 1 true⟩))

end GamelibTest.InputParity
