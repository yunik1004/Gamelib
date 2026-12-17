import Gamelib.Verification.LoopRoute.Basic
import Gamelib.Verification.Reachability.Search

/-! Find the shortest setup and nonempty return by combined input count. -/

namespace Gamelib

inductive LoopResult (A : Type) where
  | found (setup loop : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

def LoopResult.Spec {A : Type} (valid : List A → List A → Prop) (limit : Nat) :
    LoopResult A → Prop
  | .found setup loop => valid setup loop ∧ setup.length + loop.length ≤ limit ∧
      ∀ xs ys, valid xs ys → setup.length + loop.length ≤ xs.length + ys.length
  | .unreachable => ∀ xs ys, ¬valid xs ys
  | .cutoff => ∀ xs ys, valid xs ys → limit < xs.length + ys.length
  | .invalidCertificate => True

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

-- Tag each input with its phase. The first loop step saves the state
-- before moving, so a goal always requires at least one loop input.
private def phases : System (S × Option S) (Bool × A) Unit where
  initial := (m.initial,none)
  step
    | (s,none),(false,a) => (m.step s a).map fun c => ⟨(c.state,none),[]⟩
    | (_,some _),(false,_) => none
    | (s,start),(true,a) => ((m.loopSteps keep).step s a).map fun c =>
        ⟨(c.state,some (start.getD s)),[]⟩

private def tag (b : Bool) (xs : List A) := xs.map (fun a => (b,a))

variable [DecidableEq S]
private def back (x : S × Option S) := x.2 == some x.1

private theorem loop_phase (s t : S) (path : List (Bool × A)) :
    ((m.phases keep).endpoint (s,some t) path).any back ↔
      ∃ ys, path = tag true ys ∧ (m.loopSteps keep).endpoint s ys = some t := by
  induction path generalizing s with
  | nil => simp [endpoint,back,tag]; exact eq_comm
  | cons p rest ih =>
    obtain ⟨b,a⟩ := p
    have reduce : (∃ ys, (b,a) :: rest = tag true ys ∧
        (m.loopSteps keep).endpoint s ys = some t) ↔
        b = true ∧ ∃ ys, rest = tag true ys ∧ (m.loopSteps keep).endpoint s (a::ys) = some t := by
      constructor
      · rintro ⟨_|⟨x,xs⟩,eq,run⟩
        · contradiction
        simp [tag] at eq
        obtain ⟨⟨rfl,rfl⟩,eq⟩ := eq
        exact ⟨rfl,xs,eq,run⟩
      · rintro ⟨rfl,ys,rfl,run⟩
        exact ⟨a::ys,rfl,run⟩
    rw [reduce]
    cases b
    · simp [endpoint,phases]
    · cases h : (m.loopSteps keep).step s a <;> simp [endpoint,phases,h]
      exact ih _

private theorem split_phase (s : S) (path : List (Bool × A))
    (hit : ((m.phases keep).endpoint (s,none) path).any back) :
    ∃ xs ys, path = tag false xs ++ tag true ys ∧ ys ≠ [] ∧
      ∃ t, m.endpoint s xs = some t ∧ (m.loopSteps keep).endpoint t ys = some t := by
  induction path generalizing s with
  | nil => simp [endpoint,back] at hit
  | cons p rest ih =>
    obtain ⟨b,a⟩ := p
    cases b
    · cases h : m.step s a with
      | none => simp [endpoint,phases,h] at hit
      | some c =>
        simp [endpoint,phases,h] at hit
        obtain ⟨xs,ys,rfl,ne,t,run,cycle⟩ := ih c.state hit
        exact ⟨a::xs,ys,rfl,ne,t,by simp [endpoint,h,run],cycle⟩
    · cases h : (m.loopSteps keep).step s a with
      | none => simp [endpoint,phases,h] at hit
      | some c =>
        simp [endpoint,phases,h] at hit
        obtain ⟨ys,rfl,run⟩ := (m.loop_phase keep c.state s rest).mp hit
        exact ⟨[],a::ys,rfl,by simp,s,rfl,by simp [endpoint,h,run]⟩

private theorem join_phase (s t : S) (xs ys : List A) (ne : ys ≠ [])
    (run : m.endpoint s xs = some t) (cycle : (m.loopSteps keep).endpoint t ys = some t) :
    ((m.phases keep).endpoint (s,none) (tag false xs ++ tag true ys)).any back := by
  induction xs generalizing s with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons a rest =>
      simp [endpoint] at run
      subst s
      cases h : (m.loopSteps keep).step t a with
      | none => simp [endpoint,h] at cycle
      | some c =>
        simp [endpoint,h] at cycle
        simp [tag,endpoint,phases,h]
        exact (m.loop_phase keep c.state t (tag true rest)).mpr ⟨rest,rfl,cycle⟩
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp [endpoint,h] at run
      simp [tag,endpoint,phases,h]
      exact ih _ run

private theorem tagged_allowed (actions xs ys : List A) :
    (∀ x ∈ tag false xs ++ tag true ys, x ∈ tag false actions ++ tag true actions) ↔
      ∀ a ∈ xs ++ ys, a ∈ actions := by
  simp [tag]
  grind

private def decode (b : Bool) (path : List (Bool × A)) :=
  (path.filter (fun x => x.1 == b)).map Prod.snd

private theorem decoded (xs ys : List A) :
    decode false (tag false xs ++ tag true ys) = xs ∧
    decode true (tag false xs ++ tag true ys) = ys := by
  simp [decode,tag,List.filter_append,List.filter_map,Function.comp_def]
  have yes (zs : List A) : zs.filter (fun _ => true) = zs := List.filter_eq_self.mpr (by simp)
  have no (zs : List A) : zs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [yes,no]

variable [Hashable S] [DecidableEq A]

/-- Find a shortest setup and nonempty loop by combined input count.
The predicate restricts only the loop. -/
def findLoop (actions : List A) (limit : Nat) : LoopResult A :=
  match (m.phases keep).findRoute (tag false actions ++ tag true actions) limit back with
  | .found path => .found (decode false path) (decode true path)
  | .cutoff => .cutoff
  | .unreachable => .unreachable
  | .invalidCertificate => .invalidCertificate

theorem findLoop_sound (actions : List A) (limit : Nat) :
    LoopResult.Spec (m.Loops keep actions) limit (m.findLoop keep actions limit) := by
  let machine := m.phases keep
  let keys := tag false actions ++ tag true actions
  have encode (xs ys : List A) (ok : m.Loops keep actions xs ys) :
      machine.Reaches keys back (tag false xs ++ tag true ys) := by
    obtain ⟨allowed,ne,t,run,cycle⟩ := ok
    refine ⟨(tagged_allowed ..).mpr allowed,?_⟩
    have hit := m.join_phase keep m.initial t xs ys ne run cycle
    rw [endpoint_eq] at hit
    cases r : (m.phases keep).runFrom (m.initial,none) (tag false xs ++ tag true ys) with
    | none => simp [r] at hit
    | some out => exact ⟨out,r,by rw [r] at hit; exact hit⟩
  have spec : RouteResult.Spec (machine.Reaches keys back) limit
      (machine.findRoute keys limit back) := machine.findRoute_sound rfl
  unfold findLoop
  cases h : machine.findRoute keys limit back <;> rw [h] at spec
  · rename_i path
    obtain ⟨⟨allowed,out,run,yes⟩,le,best⟩ := spec
    have hit : (machine.endpoint machine.initial path).any back = true := by
      rw [endpoint_eq,show machine.runFrom machine.initial path = some out from run]
      exact yes
    obtain ⟨xs,ys,rfl,ne,witness⟩ := m.split_phase keep m.initial _ hit
    obtain ⟨left,right⟩ := decoded xs ys
    simp only [LoopResult.Spec,left,right]
    refine ⟨⟨(tagged_allowed ..).mp allowed,ne,witness⟩,by simpa [tag] using le,?_⟩
    intro a b ok
    simpa [tag] using best _ (encode a b ok)
  · exact fun xs ys ok => spec _ (encode xs ys ok)
  · intro xs ys ok
    simpa [tag] using spec _ (encode xs ys ok)
  · trivial

end System
end Gamelib
