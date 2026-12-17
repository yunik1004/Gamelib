import Gamelib.Presentation.ParticlePlayback
import Gamelib.Presentation.ParticlePeak
import Gamelib.Presentation.ParticleReport.CopyLimit
import Gamelib.Presentation.ParticleReport.Contributions

namespace Gamelib.Particle

variable {E I : Type}

variable (w : Window) (markers : Timeline Nat E) (templates : E → List (Emitter I))
  (cost : I → Nat)

/-- One layer with a local clock and an attained peak over all emission cuts. -/
structure LoopLayer where
  sample : Nat → Nat → Nat
  peakTick : Nat
  peakLoad : Nat
  attained : sample peakTick (peakTick+1) = peakLoad
  bounded : ∀ t cut, sample t cut ≤ peakLoad

/-- Cache the all-time peak once per independently timed layer. -/
def loopLayer : LoopLayer :=
  let peak := loopPeak w markers templates cost
  ⟨fun t cut => loopLoadAt w markers templates cost t cut,peak.1,peak.2,
    (loopPeak_spec w markers templates cost).1.symm,
    (loopPeak_cuts_iff w markers templates cost peak.2).mp (Nat.le_refl _)⟩

namespace LoopLayer
variable (base copy : LoopLayer)

/-- Sample after shifting both the clock and emission cutoff to local time. -/
def loadAt (launch : Launch) (t : Nat) :=
  if launch.start ≤ t then base.sample (t-launch.start) (launch.cut-launch.start) else 0

/-- Total load from one base launch and a list of independent copy launches. -/
def combined (main : Launch) (others : List Launch) (t : Nat) :=
  base.loadAt main t + (others.map fun x => copy.loadAt x t).sum

theorem combined_le (main : Launch) (others : List Launch) (t : Nat) :
    base.combined copy main others t ≤ base.peakLoad + others.length * copy.peakLoad := by
  have bound (layer : LoopLayer) (x : Launch) : layer.loadAt x t ≤ layer.peakLoad := by
    unfold loadAt
    split
    · exact layer.bounded _ _
    · exact Nat.zero_le _
  apply Nat.add_le_add (bound base main)
  induction others with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm _ copy.peakLoad]
    exact Nat.add_le_add (bound copy x) ih

/-- A common global tick where both local peaks can occur. -/
def alignmentTick := max base.peakTick copy.peakTick

/-- Start this layer so that its local peak occurs at the requested tick.
The requested tick must be at least the local peak tick. -/
def align (tick : Nat) : Launch := ⟨tick-base.peakTick,tick+1⟩

theorem loadAt_align (tick : Nat) (late : base.peakTick ≤ tick) :
    base.loadAt (base.align tick) tick = base.peakLoad := by
  simp [loadAt,align,show tick - (tick-base.peakTick) = base.peakTick by omega,
    show tick+1 - (tick-base.peakTick) = base.peakTick+1 by omega,base.attained]

/-- Aligning all peaks attains the bound even when the two loops have
different periods or their largest bursts occur only in the intro. -/
theorem combined_align (n : Nat) :
    let t := base.alignmentTick copy
    base.combined copy (base.align t) (List.replicate n (copy.align t)) t =
      base.peakLoad + n * copy.peakLoad := by
  simp [combined,alignmentTick,List.sum_replicate_nat,
    base.loadAt_align _ (Nat.le_max_left _ copy.peakTick),
    copy.loadAt_align _ (Nat.le_max_right base.peakTick _)]

/-- Exact copy capacity when all starts, including the base start, are free. -/
def copyLimit (budget : Nat) : CopyLimit :=
  CopyLimit.ofLoads base.peakLoad copy.peakLoad budget

theorem copyLimit_iff (budget n : Nat) :
    (base.copyLimit copy budget).allows n ↔
      ∀ main others t, others.length = n → base.combined copy main others t ≤ budget := by
  rw [copyLimit,CopyLimit.ofLoads_iff]
  constructor
  · intro ok main others t size
    apply Nat.le_trans (base.combined_le copy main others t)
    rwa [size]
  · intro safe
    rw [← base.combined_align copy n]
    exact safe _ _ _ (List.length_replicate ..)

end LoopLayer

theorem launchContributions_sum (x : Launch) (t n : Nat) :
    ((launchContributions w markers templates cost x t n).map Contribution.load).sum =
      n * (loopLayer w markers templates cost).loadAt x t := by
  exact launchContributions_load w markers templates cost x t n

end Gamelib.Particle
