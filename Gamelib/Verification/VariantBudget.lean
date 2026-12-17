import Gamelib.Core.Threshold.Witness
import Gamelib.Verification.VariantStrategy
import Gamelib.Verification.VariantCost

namespace Gamelib.VariantPlan

variable {S A E V : Type} (p : VariantPlan S A E V) (game : System S A E)
  (actions : List A) (catalog : List V) (price : Pricing S A E V)

/-- A recording may continue if any listed action is playable. Otherwise
this visit must also meet the required ending. -/
def canEnd (s : S) (v : V) :=
  price.finish v || actions.any fun a => (game.step s a).isSome

/-- A closed set of affordable replies, with the balance measured after
the current visit. The opening visit is paid before the first action. -/
def Affordable (budget : Nat) : Prop :=
  ∃ keep : S → V → Nat → Prop,
    (∃ v ∈ catalog, v ∈ p.available game.initial ∧ canEnd game actions price game.initial v ∧
      price.visit game.initial v ≤ budget ∧ keep game.initial v (budget-price.visit game.initial v)) ∧
    ∀ s u balance, keep s u balance → ∀ a ∈ actions, ∀ out, game.step s a = some out →
      ∃ v ∈ catalog, v ∈ p.available out.state ∧ p.allows s a out u v ∧
        canEnd game actions price out.state v ∧
        let cost := price.change s a out u v + price.visit out.state v
        cost ≤ balance ∧ keep out.state v (balance-cost)

theorem affordable_mono {low high : Nat} (le : low ≤ high)
    (ok : p.Affordable game actions catalog price low) :
    p.Affordable game actions catalog price high := by
  obtain ⟨keep,⟨v,key,mem,finish,pay,init⟩,closed⟩ := ok
  refine ⟨fun s u b => ∃ n, keep s u n ∧ n ≤ b,
    ⟨v,key,mem,finish,by omega,_,init,by omega⟩,?_⟩
  rintro s u b ⟨n,live,bound⟩ a use out step
  obtain ⟨w,k,m,edge,last,cost,next⟩ := closed s u n live a use out step
  exact ⟨w,k,m,edge,last,by omega,_,next,by omega⟩

abbrev BudgetState (S V : Type) := Option (S × V × Nat)

variable [DecidableEq V]

/-- The budget does not disable player actions. An unaffordable reply fails. -/
def budgetGame (budget : Nat) : ResponseGame (BudgetState S V) (Option A) V where
  inputs := none :: actions.map some
  keys := catalog
  enabled
    | none, none => true
    | some (s,_,_), some a => (game.step s a).isSome
    | _, _ => false
  step
    | none, none, v =>
      let cost := price.visit game.initial v
      if v ∈ p.available game.initial ∧ canEnd game actions price game.initial v ∧ cost ≤ budget
      then some (some (game.initial,v,budget-cost)) else none
    | some (s,u,b), some a, v => do
      let out ← game.step s a
      let cost := price.change s a out u v + price.visit out.state v
      if v ∈ p.available out.state ∧ p.allows s a out u v ∧
          canEnd game actions price out.state v ∧ cost ≤ b then
        some (some (out.state,v,b-cost)) else none
    | _, _, _ => none

theorem affordable_iff (budget : Nat) :
    p.Affordable game actions catalog price budget ↔
      ∃ P, (p.budgetGame game actions catalog price budget).Safe P ∧ P none := by
  constructor
  · rintro ⟨keep,⟨v,key,mem,finish,pay,init⟩,closed⟩
    let P : BudgetState S V → Prop
      | none => True
      | some (s,u,b) => keep s u b
    refine ⟨P,?_,trivial⟩
    intro state safe input use enabled
    cases state with
    | none =>
      cases input with
      | some => contradiction
      | none => exact ⟨v,key,some (game.initial,v,budget-price.visit game.initial v),
          by simp [budgetGame,mem,finish,pay],init⟩
    | some current =>
      obtain ⟨s,u,b⟩ := current
      cases input with
      | none => contradiction
      | some a =>
        have use' : a ∈ actions := by simpa [budgetGame] using use
        obtain ⟨out,step⟩ := Option.isSome_iff_exists.mp
          (show (game.step s a).isSome from enabled)
        obtain ⟨w,k,m,ok,last,cost,next⟩ := closed s u b safe a use' out step
        exact ⟨w,k,some (out.state,w,b-(price.change s a out u w + price.visit out.state w)),
          by simp [budgetGame,step,m,ok,last,cost],next⟩
  · rintro ⟨P,safe,initial⟩
    refine ⟨fun s v b => P (some (s,v,b)),?_,?_⟩
    · obtain ⟨v,key,t,step,mem⟩ := safe none initial none (by simp [budgetGame]) rfl
      simp [budgetGame] at step
      obtain ⟨⟨m,ok,cost⟩,rfl⟩ := step
      exact ⟨v,key,m,ok,cost,mem⟩
    · intro s u b keep a use out step
      obtain ⟨v,key,t,move,mem⟩ := safe (some (s,u,b)) keep (some a)
        (by simp [budgetGame,use]) (by simp [budgetGame,step])
      simp [budgetGame,step] at move
      obtain ⟨⟨m,ok,last,cost⟩,rfl⟩ := move
      exact ⟨v,key,m,ok,last,cost,mem⟩

variable [DecidableEq S] [Hashable S] [Hashable V] (budget limit : Nat)

def budgetStrategy :=
  (p.budgetGame game actions catalog price budget).synthesize none (limit+1)

theorem budgetStrategy_spec :
    let g := p.budgetGame game actions catalog price budget
    match p.budgetStrategy game actions catalog price budget limit with
    | .ready safe => none ∈ safe ∧ g.Safe (· ∈ safe) ∧ p.Affordable game actions catalog price budget
    | .impossible => ¬ p.Affordable game actions catalog price budget
    | .cutoff => ¬ g.closed (g.explored none (limit+1)) := by
  let g := p.budgetGame game actions catalog price budget
  have spec := g.synthesize_spec none (limit+1)
  unfold budgetStrategy
  dsimp only
  cases h : g.synthesize none (limit+1) with
  | ready safe =>
    rw [h] at spec
    exact ⟨spec.1,spec.2.1,(p.affordable_iff game actions catalog price budget).mpr
      ⟨_,spec.2.1,spec.1⟩⟩
  | impossible =>
    rw [h] at spec
    exact mt (p.affordable_iff game actions catalog price budget).mp spec
  | cutoff => exact g.cutoff_not_closed h

variable [DecidableEq A] (safe : List (BudgetState S V))

/-- Replay a table and report the actual charges, including the opening visit. -/
def budgetDisplay (path : List A) : Option (Selection V) := do
  let (first :: rest,some (_,_,left)) ←
    (p.budgetGame game actions catalog price budget).respond safe none (none :: path.map some)
    | none
  return ⟨first,rest,budget-left⟩

omit [Hashable S] [Hashable V] in
private theorem continue_budget
    (closed : (p.budgetGame game actions catalog price budget).Safe (· ∈ safe))
    (s : S) (u : V) (b : Nat) (mem : some (s,u,b) ∈ safe)
    (available : u ∈ p.available s) (endOk : canEnd game actions price s u)
    (path : List A) (allowed : ∀ a ∈ path, a ∈ actions) (t : S)
    (run : game.endpoint s path = some t) :
    ∃ vs last left, (p.budgetGame game actions catalog price budget).respond safe
        (some (s,u,b)) (path.map some) = some (vs,some (t,last,left)) ∧ left ≤ b ∧
      p.Valid game { price with finish := canEnd game actions price t } s path
        ⟨u,vs,price.visit s u + (b-left)⟩ := by
  induction path generalizing s u b with
  | nil =>
    simp [System.endpoint] at run
    subst t
    exact ⟨[],u,b,rfl,Nat.le_refl _,available,endOk,rfl,by simp⟩
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.endpoint,step] at run
    | some out =>
      simp [System.endpoint,step] at run
      obtain ⟨w,_,state,reply,move,live⟩ :=
        (p.budgetGame game actions catalog price budget).reply_exists closed mem (i := some a)
          (by simp [budgetGame,allowed a (by simp)]) (by simp [budgetGame,step])
      simp [budgetGame,step] at move
      obtain ⟨⟨ok,edge,finish,cost⟩,rfl⟩ := move
      obtain ⟨vs,last,left,tail,le,valid⟩ :=
        ih out.state w _ live ok finish (fun x m => allowed x (by simp [m])) run
      refine ⟨w :: vs,last,left,by simp [ResponseGame.respond,reply,tail],by omega,
        available,out,_,step,edge,valid,rfl,?_⟩
      dsimp
      omega

theorem budgetDisplay_spec
    (ready : p.budgetStrategy game actions catalog price budget limit = .ready safe)
    (path : List A) (allowed : ∀ a ∈ path, a ∈ actions) {out}
    (run : game.replay path = some out) :
    ∃ r, p.budgetDisplay game actions catalog price budget safe path = some r ∧
      r.cost ≤ budget ∧ p.Valid game { price with finish := canEnd game actions price out.state }
        game.initial path r := by
  have spec := p.budgetStrategy_spec game actions catalog price budget limit
  rw [ready] at spec
  obtain ⟨init,closed,_⟩ := spec
  obtain ⟨v,_,state,reply,move,live⟩ :=
    (p.budgetGame game actions catalog price budget).reply_exists closed init
      (i := none) (by simp [budgetGame]) rfl
  simp [budgetGame] at move
  obtain ⟨⟨ok,finish,cost⟩,rfl⟩ := move
  have endpoint : game.endpoint game.initial path = some out.state := by
    rw [System.endpoint_eq,show game.runFrom game.initial path = some out from run]
    rfl
  obtain ⟨vs,last,left,tail,le,valid⟩ :=
    p.continue_budget game actions catalog price budget safe closed _ v _ live ok finish
      path allowed _ endpoint
  refine ⟨⟨v,vs,budget-left⟩,by simp [budgetDisplay,ResponseGame.respond,reply,tail],
    Nat.sub_le _ _,?_⟩
  rw [show budget-left = price.visit game.initial v +
    (budget-price.visit game.initial v-left) by omega]
  exact valid

/-- A cutoff at the lower bound prevents a minimum claim. A known upper
bound includes its executable strategy. -/
inductive BudgetSearch (S V : Type) where
  | minimum (amount : Nat) (table : List (BudgetState S V))
  | overCap
  | unresolved (lower : Nat) (upper : Option (Nat × List (BudgetState S V)))
  deriving Repr, DecidableEq

variable (cap : Nat)

private def probe (n : Nat) : Option (Option (List (BudgetState S V))) :=
  match p.budgetStrategy game actions catalog price n limit with
  | .impossible => none
  | .cutoff => some none
  | .ready table => some (some table)

/-- Bound the minimum without assuming that cutoffs occur in any particular order. -/
def minimumBudget : BudgetSearch S V :=
  let test := p.probe game actions catalog price limit
  match Threshold.findWith? test cap with
  | none => .overCap
  | some (n,some table) => .minimum n table
  | some (n,none) =>
    match Threshold.findWith? (fun k => (test k).join) cap with
    | some upper => .unresolved n (some upper)
    | none => if (test cap).isNone then .overCap else .unresolved n none

omit [DecidableEq A] in
private theorem probe_none {n : Nat} (miss : p.probe game actions catalog price limit n = none) :
    ¬ p.Affordable game actions catalog price n := by
  have spec := p.budgetStrategy_spec game actions catalog price n limit
  unfold probe at miss
  cases h : p.budgetStrategy game actions catalog price n limit <;>
    rw [h] at miss spec <;> first | contradiction | exact spec

omit [DecidableEq A] in
theorem minimumBudget_spec :
    let feasible := p.Affordable game actions catalog price
    let check := fun n => p.budgetStrategy game actions catalog price n limit
    match p.minimumBudget game actions catalog price limit cap with
    | .overCap => ∀ n, n ≤ cap → ¬ feasible n
    | .minimum n table => n ≤ cap ∧ check n = .ready table ∧ ∀ k, feasible k ↔ n ≤ k
    | .unresolved lo upper => lo ≤ cap ∧ check lo = .cutoff ∧ (∀ k, feasible k → lo ≤ k) ∧
        match upper with
        | none => check cap = .cutoff
        | some (hi,table) => lo < hi ∧ hi ≤ cap ∧ check hi = .ready table ∧
            ∀ k, hi ≤ k → feasible k := by
  let test := p.probe game actions catalog price limit
  let feasible := p.Affordable game actions catalog price
  let check := fun n => p.budgetStrategy game actions catalog price n limit
  have over (miss : test cap = none) : ∀ n, n ≤ cap → ¬ feasible n :=
    fun _ le ok => p.probe_none game actions catalog price limit miss
      (p.affordable_mono game actions catalog price le ok)
  have ready (n table) (hit : test n = some (some table)) :
      check n = .ready table ∧ ∀ k, n ≤ k → feasible k := by
    have spec := p.budgetStrategy_spec game actions catalog price n limit
    unfold test probe at hit
    cases h : p.budgetStrategy game actions catalog price n limit <;>
      rw [h] at hit spec <;> simp at hit
    cases hit
    exact ⟨h,fun _ le => p.affordable_mono game actions catalog price le spec.2.2⟩
  have unknown (n) (hit : test n = some none) : check n = .cutoff := by
    unfold test probe at hit
    cases h : p.budgetStrategy game actions catalog price n limit <;>
      rw [h] at hit <;> simp at hit
    exact h
  have bound := Threshold.findWith_boundary test cap
  unfold minimumBudget
  dsimp only
  cases h : Threshold.findWith? test cap with
  | none => rw [h] at bound; exact over bound
  | some pair =>
    obtain ⟨n,result⟩ := pair
    rw [h] at bound
    obtain ⟨hit,le,prev⟩ := bound
    have low (k) (ok : feasible k) : n ≤ k := by
      by_cases lt : k < n
      · have miss := prev.resolve_left (by omega)
        exact (p.probe_none game actions catalog price limit miss
          (p.affordable_mono game actions catalog price (show k ≤ n-1 by omega) ok)).elim
      omega
    cases result with
    | some table =>
      obtain ⟨eq,up⟩ := ready n table hit
      exact ⟨le,eq,fun k => ⟨low k,up k⟩⟩
    | none =>
      have second := Threshold.findWith_boundary (fun k => (test k).join) cap
      dsimp only
      cases h₂ : Threshold.findWith? (fun k => (test k).join) cap with
      | none =>
        rw [h₂] at second
        cases top : p.probe game actions catalog price limit cap with
        | none => exact over top
        | some value =>
          cases value with
          | none => exact ⟨le,unknown n hit,low,unknown cap top⟩
          | some table => simp [test,top] at second
      | some pair =>
        obtain ⟨hi,table⟩ := pair
        rw [h₂] at second
        obtain ⟨yes,below,_⟩ := second
        have eq : test hi = some (some table) := by cases t : test hi <;> simp [t] at yes ⊢; exact yes
        obtain ⟨ok,up⟩ := ready hi table eq
        have := low hi (up hi (Nat.le_refl _))
        have ne : n ≠ hi := by intro e; subst hi; simp [hit] at eq
        exact ⟨le,unknown n hit,low,by omega,below,ok,up⟩

end Gamelib.VariantPlan
