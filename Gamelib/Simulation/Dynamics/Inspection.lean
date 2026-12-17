import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

/-- Evaluate only the final transition, discarding setup signals. An empty path returns
the base value. A rejected action anywhere in the path returns none. -/
def inspectLast {V : Type} (base : V) (read : S → A → Change S E → V)
    (path : List A) : Option V :=
  match path.getLast? with
  | none => some base
  | some a => do
    let s ← m.endpoint m.initial path.dropLast
    let out ← m.step s a
    return read s a out

theorem inspectLast_append {V : Type} (base : V) (read : S → A → Change S E → V)
    (prior : List A) (a : A) :
    m.inspectLast base read (prior ++ [a]) = (do
      let before ← m.replay prior
      let out ← m.step before.state a
      return read before.state a out) := by
  simp [inspectLast,List.getLast?_append,endpoint_eq,replay]
  cases m.runFrom m.initial prior <;> rfl

theorem inspectLast_map {V W : Type} (base : V) (read : S → A → Change S E → V)
    (path : List A) (f : V → W) :
    (m.inspectLast base read path).map f =
      m.inspectLast (f base) (fun s a out => f (read s a out)) path := by
  unfold inspectLast
  cases path.getLast? with
  | none => rfl
  | some a =>
    cases m.endpoint m.initial path.dropLast with
    | none => rfl
    | some s => cases h : m.step s a <;> simp [h]

-- Stop at the first rejection and avoid copying the setup path.
private def inspectFrom {V : Type} (base : V) (read : S → A → Change S E → V)
    (s : S) : List A → Option V
  | [] => some base
  | a :: rest =>
    match m.step s a with
    | none => none
    | some c =>
      match rest with
      | [] => some (read s a c)
      | _ :: _ => inspectFrom base read c.state rest

private theorem inspectFrom_eq {V : Type} (base : V) (read : S → A → Change S E → V)
    (s : S) (xs : List A) :
    m.inspectFrom base read s xs =
      match xs.getLast? with
      | none => some base
      | some a => do
        let before ← m.endpoint s xs.dropLast
        let c ← m.step before a
        return read before a c := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [inspectFrom,endpoint]; cases m.step s a <;> rfl
    | cons b bs =>
      obtain ⟨last,h⟩ := Option.isSome_iff_exists.mp
        (show (b :: bs).getLast?.isSome by simp)
      rw [inspectFrom]
      cases step : m.step s a <;>
        simp [endpoint,step,ih,h]

private def inspectFast {V : Type} (base : V) (read : S → A → Change S E → V)
    (xs : List A) := m.inspectFrom base read m.initial xs

@[csimp] private theorem inspectLast_fast : @inspectLast = @inspectFast := by
  funext S A E m V base read xs
  exact (m.inspectFrom_eq base read m.initial xs).symm

end Gamelib.System
