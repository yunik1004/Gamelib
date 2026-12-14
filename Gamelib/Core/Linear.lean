namespace Gamelib.Linear

abbrev Matrix := Array (Array Rat)

/-- Gauss-Jordan elimination on an augmented square system with one or more RHS columns. -/
private def reduce (rows : Array (Array Rat)) : Option (Array (Array Rat)) := do
  if rows.isEmpty then return #[]
  let width := rows[0]!.size
  guard (width > rows.size && rows.all (fun row => row.size == width))
  let mut a := rows
  for i in [:rows.size] do
    let mut pivot := i
    for _ in [i:rows.size] do
      if a[pivot]![i]! != 0 then break
      pivot := pivot+1
    guard (pivot < rows.size)
    a := a.swapIfInBounds i pivot
    let divisor := a[i]![i]!
    let row := a[i]!.map (· / divisor)
    a := a.set! i row
    for j in [:rows.size] do
      if i != j then
        let factor := a[j]![i]!
        if factor != 0 then
          a := a.set! j (a[j]!.mapIdx fun k v => v - factor * row[k]!)
  return a.map fun row => row.extract rows.size width

/-- Variables index the rows of the solution. Each right-hand side has its own column. -/
def satisfies (rows solution : Matrix) : Bool := Id.run do
  let n := rows.size
  if n == 0 then return solution.isEmpty
  let width := rows[0]!.size
  unless width > n && rows.all (·.size == width) && solution.size == n &&
      solution.all (·.size == width-n) do return false
  for row in rows do
    for j in [:width-n] do
      let mut total : Rat := 0
      for i in [:n] do
        total := total + row[i]! * solution[i]![j]!
      if total != row[n+j]! then return false
  return true

/-- Solve a square system augmented by one or more result columns.
Reject singular or malformed inputs and check every equation before returning. -/
def solve (rows : Matrix) : Option Matrix :=
  (reduce rows).filter (satisfies rows)

theorem solve_sound {rows solution : Matrix} (h : solve rows = some solution) :
    satisfies rows solution := by
  unfold solve at h
  cases e : reduce rows with
  | none => simp [e] at h
  | some result =>
    simp [e,Option.filter] at h
    exact h.2 ▸ h.1

end Gamelib.Linear
