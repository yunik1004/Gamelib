import Gamelib.Presentation.Smoke

namespace GamelibTest.Smoke
open Gamelib Gamelib.Smoke

def flow : Flux := {advection := 1/2,diffusion := 1/4}
def drift : Flux := {advection := 1,diffusion := 0}
def mix : Flux := {advection := 0,diffusion := 1/2}
def mass (n : Nat) : Mass := ⟨n,Rat.natCast_nonneg⟩
def field : Field Nat := (∅ : Field Nat).insert 0 (mass 8)
def links : List (Link Nat) := [⟨0,1,drift⟩,⟨1,2,mix⟩]
def totals (f : Field Nat) := [0,1,2].map fun k => (f.getD k (mass 0)).value
#guard flow.transfer (mass 8) (mass 4) == (mass 5,mass 7)
#guard totals (transport field links) == [0,4,4]
#guard totals (transport field links.reverse) == [0,8,0]
#guard totals (transport field [⟨0,0,drift⟩]) == [8,0,0]
#guard totals (transport field (List.replicate 10000 ⟨0,1,mix⟩)) == [4,4,0]

def particles : List (Particle.Body Nat) :=
  [⟨0,{},3⟩,⟨1,{origin := ⟨2,0,0⟩},2⟩,⟨2,{},0⟩]
def run (walls : List (Nat × Box3)) :=
  step ∅ [] (fun _ => 0) (fun _ => ⟨3,0,0⟩) (fun _ => mass 1)
    particles (1/2) walls (fun _ _ => [])
#guard totals (run []).1 == [2,0,0]
#guard (run []).2.map (·.motion.velocity.x) == [3,1]
#guard (run []).2.map (·.motion.origin.x) == [3,3]
#guard (run [(0,⟨⟨1,0,0⟩,⟨1,1,1⟩⟩)]).2.map (·.id) == [1]
#guard entrain (mass 0) ⟨10,20,0⟩ ⟨1,-2,3⟩ == ⟨1,-2,3⟩

end GamelibTest.Smoke
