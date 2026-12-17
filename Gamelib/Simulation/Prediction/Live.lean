import Gamelib.Simulation.Prediction.Live.Basic
import Gamelib.Simulation.Prediction.Live.Confirm
import Gamelib.Simulation.Prediction.Live.Update

/-! Predict, correct and confirm inputs while retaining only the pending log.
Use `Prediction.compact` to discard an existing confirmed log or `Prediction.Live.start`
to begin at an externally supplied state and absolute tick. -/
