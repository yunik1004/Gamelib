namespace Gamelib

inductive CTL (S : Type) where
  | atom (p : S → Bool)
  | neg (p : CTL S)
  | both (p q : CTL S)
  | ex (p : CTL S)
  | eu (p q : CTL S)
  | au (p q : CTL S)

namespace CTL
variable {S : Type}
def ax (p : CTL S) := neg (ex (neg p))
def ef (p : CTL S) := eu (.atom fun _ => true) p
def af (p : CTL S) := au (.atom fun _ => true) p
def eg (p : CTL S) := neg (af (neg p))
def ag (p : CTL S) := neg (ef (neg p))
def implies (p q : CTL S) := neg (both p (neg q))
end CTL

end Gamelib
