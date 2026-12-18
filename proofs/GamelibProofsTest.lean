import Lean.Util.CollectAxioms
import GamelibProofs.Drag
import GamelibProofs.SRGB
import GamelibProofs.BendBounds
import GamelibProofs.UnitDirection
import GamelibProofs.ContactTime
import GamelibProofs.LandingTime
import GamelibProofs.GuidedIK
import GamelibProofs.FreeIK
import GamelibProofs.OrbitContact
import GamelibProofs.RealMotion

/-! Check real geometry, contact times, damping bounds and sRGB contrast. -/

open Gamelib.Motion Gamelib.SRGB

-- Check every imported proof declaration, including private helpers and definitions.
-- A module may repeat equation lemmas owned by an earlier import.
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Lean.NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `GamelibProofs do continue
    for decl in data.constNames do
      let some idx := env.getModuleIdxFor? decl | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      for ax in ← Lean.collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on unexpected axiom {ax}"
      checked := checked.insert decl
  -- Keep the public entry points in the proof project and in the audit.
  -- Include the real-time and multi-link selectors.
  for decl in [``dragBounds_real, ``damp_error_real, ``dampAuto_error_real,
      ``RealContact.first?_spec, ``RealContact.first?_none,
      ``OrbitContact.first?_real, ``OrbitContact.first?_none,
      ``LandingTime.negative_real, ``LandingTime.before_real, ``Flight.crossing?_real,
      ``Flight.crossing?_conditions, ``Flight.first?_earliest,
      ``Gamelib.Animation.FreeIK.solve?_optimal, ``Gamelib.Animation.FreeIK.solve?_real,
      ``Gamelib.Animation.GuidedIK.solve?_real,
      ``Gamelib.Animation.RealChain.solve?_spec, ``Gamelib.Animation.RealChain.solve?_none,
      ``channel_real, ``luminance_real, ``contrast_real, ``inkContrast_real, ``rampContrast_real,
      ``worstRatioReal_min, ``iterationsFor_real, ``contrast_eventually, ``inkContrast_eventually,
      ``rampContrast_eventually, ``Gamelib.Animation.TwoBone.solveReal?_spec,
      ``Gamelib.Animation.TwoBone.solveRadical?_real, ``Gamelib.Radical.sqrtBounds?_real,
      ``Gamelib.Animation.TwoBone.Bend.bounds?_real, ``Gamelib.Animation.TwoBone.Bend.world_length,
      ``Gamelib.RootRatio.atLeast_real, ``Gamelib.RootRatio.bounds?_real,
      ``Gamelib.Quadratic.contactWindow_real, ``Gamelib.Quadratic.contactWindow_clear_real,
      ``Gamelib.Quadratic.contactWindow_none_real] do
    unless checked.contains decl do
      throwError "Expected proof declaration {decl} in GamelibProofs"

example : 16 / 121 ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ 1 / 4 := by
  have h : dragBounds 2 1 = some (16/121,1/4) := by decide +kernel
  have result := dragBounds_real h
  norm_num at result ⊢
  exact result

example : |(-19 : ℝ) - (-44) * Real.exp (-1)| ≤ 3 := by
  have h : damp (-44) 1 1 (3/44) 1 = some (-19) := by decide +kernel
  have result := damp_error_real h
  norm_num at result ⊢
  exact result

example : |(7 : ℝ) - 7 * Real.exp (-(0 * 12 : ℝ))| ≤ 0 := by
  have h : damp 7 0 12 0 0 = some 7 := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_zero, mul_zero] using damp_error_real h

example : |(-19 : ℝ) - (-44) * Real.exp (-1)| ≤ 3 := by
  have h : dampAuto (-44) 1 1 (3/44) = some (1,-19) := by decide +kernel
  have result := dampAuto_error_real h
  norm_num at result ⊢
  exact result

example (tol : ℚ) (pos : 0 < tol) :
    ∃ (n : ℕ) (out : ℚ), dampAuto (-5) (3/2) 2 tol = some (n,out) ∧
      |(out : ℝ) - (-5) * Real.exp (-3)| ≤ 5 * tol := by
  have success := (dampAuto_isSome (-5) (3/2) 2 tol).mpr
    ⟨by norm_num, by norm_num, pos.le, Or.inl pos⟩
  obtain ⟨⟨n, out⟩, h⟩ := Option.isSome_iff_exists.mp success
  refine ⟨n, out, h, ?_⟩
  have result := dampAuto_error_real h
  norm_num at result ⊢
  exact result

private def gray (v : UInt8) : Gamelib.RGB := ⟨v,v,v⟩

-- Adjacent gray codes fall on opposite sides of the same threshold.
example : 9/2 ≤ ratioReal (luminanceReal (gray 118)) (luminanceReal (gray 255)) := by
  have h : contrast (gray 118) (gray 255) (9/2) 12 = .pass := by decide +kernel
  simpa only [h, Rat.cast_div, Rat.cast_ofNat] using contrast_real (gray 118) (gray 255) (9/2) 12

example : ratioReal (luminanceReal (gray 119)) (luminanceReal (gray 255)) < 9/2 := by
  have h : contrast (gray 119) (gray 255) (9/2) 12 = .fail := by decide +kernel
  simpa only [h, Rat.cast_div, Rat.cast_ofNat] using contrast_real (gray 119) (gray 255) (9/2) 12

example : ratioReal (blendReal (luminanceReal (gray 118)) 0 (luminanceReal (gray 255)))
    (luminanceReal (gray 255)) < 9/2 := by
  have h : inkContrast (gray 118) (gray 255) 0 (9/2) 0 = .fail := by decide +kernel
  simpa only [h, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using
    inkContrast_real (gray 118) (gray 255) 0 (9/2) 0

example : 67/20 ≤ ratioReal
    (blendReal (luminanceReal (gray 118)) (9/10) (luminanceReal (gray 255)))
    (luminanceReal (gray 255)) := by
  have h : inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 = .pass := by decide +kernel
  simpa only [h, Rat.cast_div, Rat.cast_ofNat] using
    inkContrast_real (gray 118) (gray 255) (9/10) (67/20) 12

example : ∃ y : ℝ, min (luminanceReal (gray 0)) (luminanceReal (gray 255)) ≤ y ∧
    y ≤ max (luminanceReal (gray 0)) (luminanceReal (gray 255)) ∧
    ratioReal (luminanceReal (gray 118)) y < 4 := by
  have h : rampContrast (gray 118) (gray 0) (gray 255) 4 12 = .fail := by decide +kernel
  simpa only [h, Rat.cast_ofNat] using rampContrast_real (gray 118) (gray 0) (gray 255) 4 12

-- At exactly the requested ratio the comparison is inclusive.
example : 11 ≤ ratioReal (blendReal (luminanceReal (gray 255)) (1/2) (luminanceReal (gray 0)))
    (luminanceReal (gray 0)) := by
  have h : inkContrast (gray 255) (gray 0) (1/2) 11 0 = .pass := by decide +kernel
  simpa only [h, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    inkContrast_real (gray 255) (gray 0) (1/2) 11 0

-- A ratio at least 1/1000 away from the threshold resolves by 17 bisections.
example (ink scene : Gamelib.RGB) (n : ℕ) (hn : 17 ≤ n)
    (gap : 1/1000 ≤ |ratioReal (luminanceReal ink) (luminanceReal scene) - 9/2|) :
    contrast ink scene (9/2) n ≠ .uncertain := by
  have count : iterationsFor (9/2) (1/1000) = some 17 := by decide +kernel
  intro h
  have near := (contrast_uncertain h).trans_lt (iterationsFor_real count hn)
  push_cast at near
  exact near.not_ge gap

example : |ratioReal (blendReal (luminanceReal (gray 118)) (9/10) (luminanceReal (gray 255)))
    (luminanceReal (gray 255)) - 67/20| ≤ 87/2048 := by
  have h : inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 = .uncertain := by decide +kernel
  have bound := inkContrast_uncertain h
  norm_num at bound ⊢
  exact bound

namespace LimbTest
open Gamelib Gamelib.Animation Gamelib.Animation.TwoBone Gamelib.RealGeometry

private def arm : TwoBone := ⟨⟨0,0,0⟩,⟨5,0,0⟩,⟨10,0,0⟩⟩

-- Two five-unit links reaching two units forward need a bend height of √24.
example : arm.solveReal? ⟨2,0,0⟩ ⟨0,1,0⟩ =
    some ⟨(0,0,0),(1,√24,0),(2,0,0)⟩ := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]

example : arm.solveReal? ⟨2,0,0⟩ ⟨0,-1,0⟩ =
    some ⟨(0,0,0),(1,-√24,0),(2,0,0)⟩ := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]

example : arm.solveReal? ⟨0,0,0⟩ ⟨0,0,1⟩ =
    some ⟨(0,0,0),(0,0,5),(0,0,0)⟩ := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]
  rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]

example : arm.solveReal? ⟨10,0,0⟩ ⟨0,0,0⟩ = some arm.toReal := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]

example : arm.solveReal? ⟨11,0,0⟩ ⟨0,1,0⟩ = none ∧
    arm.solveReal? ⟨2,0,0⟩ ⟨1,0,0⟩ = none ∧
    arm.solveReal? ⟨0,0,0⟩ ⟨0,0,0⟩ = none := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]

private def bend : Bend := ⟨⟨1,0,0⟩,⟨0,1,0⟩,24⟩

example : bend.jointReal = (1,√24,0) ∧
    lengthSq (bend.jointReal - point arm.root) = 25 ∧
    lengthSq (bend.jointReal - point ⟨2,0,0⟩) = 25 := by
  have h : arm.solveRadical? ⟨2,0,0⟩ ⟨0,1,0⟩ = some bend := by decide +kernel
  refine ⟨by norm_num [bend,Bend.jointReal,point], ?_⟩
  have result := solveRadical?_real h
  norm_num [arm,Vector3.normSq,Vector3.sub_eq] at result ⊢
  exact result

private def place : Rigid3 := ⟨⟨10,0,2⟩,{q := ⟨1,0,0,1⟩}⟩

example : ∃ box, (bend.world place).bounds? 1000 = some box ∧
    box.containsReal (10-√24,1,2) := by
  have found : ((bend.world place).bounds? 1000).isSome := by decide +kernel
  obtain ⟨box,hit⟩ := Option.isSome_iff_exists.mp found
  refine ⟨box,hit,?_⟩
  have world : bend.world place = ⟨⟨10,1,2⟩,⟨-1,0,0⟩,24⟩ := by decide +kernel
  have h := Bend.bounds?_real hit
  rw [world] at h
  simpa [Bend.jointReal,point,sub_eq_add_neg] using h

example : lengthSq ((bend.world place).jointReal - point (place.point arm.root)) = 25 := by
  have h := Bend.world_length place (b := bend) (p := arm.root) (sq := 25)
    (by decide +kernel) (by decide +kernel)
  simpa using h

example : 4898/1000 ≤ √(24 : ℝ) ∧ √(24 : ℝ) ≤ 4899/1000 := by
  have h : Radical.sqrtBounds? 24 1000 = some (4898/1000,4899/1000) := by decide +kernel
  have bounds := Radical.sqrtBounds?_real h
  norm_num at bounds ⊢
  exact bounds

example : ({arm with tip := ⟨9,0,0⟩}).solveReal? ⟨0,0,0⟩ ⟨0,0,1⟩ = none := by
  norm_num [arm,solveReal?,toReal,point,RealPose.solve?,poleOffset?,lengthSq,dotReal]

example : (RealPose.mk 0 0 0).solve? 0 0 = some ⟨0,0,0⟩ := by
  norm_num [RealPose.solve?,poleOffset?,lengthSq,dotReal]

end LimbTest

namespace RealGeometryTest
open Gamelib

private def diagonal : RootRatio := ⟨1,2,by decide⟩
example : (7/10 : ℝ) ≤ diagonal.value := by
  have h := (diagonal.atLeast_real (7/10)).mp (by decide +kernel)
  norm_num at h ⊢
  exact h

private def gap : Quadratic := ⟨-1,0,2⟩
example : ∃ t ∈ Set.Icc (181/128 : ℝ) (2897/2048), gap.valueReal t = 0 := by
  have h : gap.contactWindow 2 12 = some (181/128,2897/2048) := by decide +kernel
  have hit := gap.contactWindow_real (by decide +kernel) h
  norm_num at hit ⊢
  exact hit

end RealGeometryTest

namespace RealMotionTest
open Gamelib.RealGeometry Gamelib.Animation
noncomputable section

private def graze (height : ℝ) : RealContact where
  left t := (t^2 - 1/2, height, 0)
  right _ := 0
  distance := 1
  nonneg := by norm_num
  left_cont := by fun_prop
  right_cont := continuous_const

-- A tangency at a single irrational time.
example : (graze 1).first? = some (√(1/2)) := by
  rw [RealContact.first?_spec]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
  have pos := Real.sqrt_nonneg ((1 : ℝ)/2)
  constructor
  · refine ⟨⟨pos, by nlinarith⟩, ?_⟩
    simp [graze, lengthSq, dotReal]
  · intro t ht
    obtain ⟨⟨lo,_⟩,hit⟩ := ht
    simp [graze,lengthSq,dotReal] at hit
    have hx : t^2 - 1/2 = 0 := by nlinarith [sq_nonneg (t^2 - 1/2)]
    nlinarith

example : (graze 2).first? = none := by
  rw [RealContact.first?_none]
  intro t _
  simp [graze,lengthSq,dotReal]
  nlinarith [sq_nonneg (t^2 - 1/2)]

private def arm : RealChain 3 where
  root := 0
  lower _ := (0,0,0)
  upper _ := (2,2,2)
  lengthsSq _ := 2

private def diagonal : Fin 3 → Point := fun _ => (√2,0,0)

example : arm.solve? (3 * √2,0,0) 0 ≠ none := by
  intro miss
  apply (arm.solve?_none _ _).mp miss
  refine ⟨diagonal,⟨⟨⟨?_,?_⟩,Set.mem_univ _⟩,?_⟩,?_⟩
  · intro i
    exact ⟨Real.sqrt_nonneg _, le_rfl, le_rfl⟩
  · intro i
    exact ⟨by change √(2 : ℝ) ≤ 2; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)],
      by exact ⟨by norm_num [arm,diagonal],by norm_num [arm,diagonal]⟩⟩
  · simp [diagonal,arm,lengthSq,dotReal,Real.mul_self_sqrt]
  · simp [RealChain.tip,diagonal,arm,Fin.sum_univ_succ,lengthSq,dotReal]
    ring_nf
    exact le_rfl

example (target : Point) : arm.solve? target (-1) = none := by
  rw [RealChain.solve?_none]
  rintro ⟨p,_,bad⟩
  let v := arm.tip p - target
  have h : 0 ≤ lengthSq v :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (h.trans bad)

end
end RealMotionTest
