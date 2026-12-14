namespace Gamelib

/-- Compare keys in declaration order, stopping at the first difference. -/
def byKeys {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Ordering :=
  match keys with
  | [] => .eq
  | k :: rest => match k a b with
    | .eq => byKeys rest a b
    | ord => ord

def ascending {T Key : Type} [Ord Key] (read : T → Key) (a b : T) :=
  compare (read a) (read b)

/-- A non-strict comparator suitable for stable sorting with List.mergeSort. -/
def preferBy {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Bool :=
  byKeys keys a b != .gt

end Gamelib
