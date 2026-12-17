import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.ReplayAudit.Basic

/-! Collect diagnostics in order and filter individual entries before searching. -/

namespace Gamelib.ReplayAudit
variable {S A E D F : Type} (p : ReplayAudit S A E D) (game : System S A E)

/-- Keep and transform selected diagnostics. Skipped errors do not stop
inspection or search. Rejected inputs still end the path. -/
def filterMap (select : D → Option F) : ReplayAudit S A E F where
  initial s := (p.initial s).bind select
  step s a out := (p.step s a out).bind select

/-- Keep a nonempty list of diagnostics in its original order. -/
def batch (ds : List D) : Option (List D) :=
  if ds.isEmpty then none else some ds

/-- Run every check on the same snapshot. Preserve declaration order
and repeated diagnostics, including ties at the opening. -/
def collect (checks : List (ReplayAudit S A E D)) : ReplayAudit S A E (List D) where
  initial s := batch (checks.filterMap (fun check => check.initial s))
  step s a out := batch (checks.filterMap (fun check => check.step s a out))

theorem batch_none (ds : List D) : batch ds = none ↔ ds = [] := by
  cases ds <;> simp [batch]

theorem collect_valid (checks : List (ReplayAudit S A E D)) :
    (collect checks).Valid game ↔ ∀ check ∈ checks, check.Valid game := by
  simp only [Valid,collect,batch_none,List.filterMap_eq_nil_iff]
  grind

private def scan (s : S) (i : Nat) (acc : List (ReplayReport S A E D)) :
    List A → List (ReplayReport S A E D)
  | [] => acc.reverse
  | a :: rest =>
    match game.step s a with
    | none => (ReplayReport.rejected i s a :: acc).reverse
    | some out =>
      let next := match p.step s a out with
        | none => acc
        | some err => .failed i s a out.state out.signals err :: acc
      scan out.state (i+1) next rest

/-- Record opening and transition errors in chronological order. Keep
checking after each error until the path ends or an input is rejected.
A final rejection is included. Successful inputs produce no entries. -/
def timeline (path : List A) : List (ReplayReport S A E D) :=
  p.scan game game.initial 0
    ((p.initial game.initial).map (.opening game.initial ·)).toList path

private theorem scan_acc (s : S) (i : Nat) (path : List A) (acc : List (ReplayReport S A E D)) :
    p.scan game s i acc path = acc.reverse ++ p.scan game s i [] path := by
  induction path generalizing s i acc with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan,scan]
    cases step : game.step s a with
    | none => simp
    | some out =>
      cases h : p.step s a out with
      | none => simpa [h] using ih out.state (i+1) acc
      | some err =>
        simp only [h]
        rw [ih _ _ (_ :: acc),ih _ _ [_]]
        simp

private theorem scan_cons (s : S) (i : Nat) (a : A) (rest : List A) :
    p.scan game s i [] (a :: rest) =
      match game.step s a with
      | none => [.rejected i s a]
      | some out =>
        match p.step s a out with
        | none => p.scan game out.state (i+1) [] rest
        | some d => .failed i s a out.state out.signals d :: p.scan game out.state (i+1) [] rest := by
  rw [scan]
  cases game.step s a with
  | none => rfl
  | some out =>
    cases h : p.step s a out with
    | none => simp [h]
    | some err =>
      simp only [h]
      rw [p.scan_acc game _ _ _ [_]]
      rfl

theorem timeline_first (path : List A) :
    (p.timeline game path).head? =
      match p.inspect game path with
      | .passed _ => none
      | report => some report := by
  have aux (s : S) (i : Nat) (xs : List A) :
      (p.scan game s i [] xs).head? =
        match p.inspectFrom game s i xs with
        | .passed _ => none
        | report => some report := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      rw [scan_cons,inspectFrom]
      cases game.step s a with
      | none => rfl
      | some out =>
        cases h : p.step s a out <;> simp [h,ih]
  rw [timeline,scan_acc,inspect]
  cases p.initial game.initial <;> simp [aux]

theorem timeline_nil_iff (path : List A) :
    p.timeline game path = [] ↔ ∃ s, p.inspect game path = .passed s := by
  rw [← List.head?_eq_none_iff,p.timeline_first]
  cases p.inspect game path <;> simp

/-- A filtered audit diagnoses the first selected error in the full timeline. -/
theorem filterMap_diagnose (select : D → Option F) (path : List A) :
    (p.filterMap select).diagnose game path =
      ((p.timeline game path).filterMap fun r => r.diagnostic.bind select).head? := by
  have aux (s : S) (i : Nat) (xs : List A) :
      game.firstInputIssue (p.filterMap select).issue s xs =
        ((p.scan game s i [] xs).filterMap fun r => r.diagnostic.bind select).head? := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      rw [System.firstInputIssue,scan_cons]
      cases step : game.step s a with
      | none => rfl
      | some out =>
        cases h : p.step s a out with
        | none => simpa [issue,filterMap,h] using ih out.state (i+1)
        | some d =>
          cases pick : select d with
          | none =>
            simpa [issue,filterMap,h,List.filterMap_cons,ReplayReport.diagnostic,pick]
              using ih out.state (i+1)
          | some => simp [issue,filterMap,h,ReplayReport.diagnostic,pick]
  rw [timeline,scan_acc,diagnose]
  cases h : p.initial game.initial with
  | none => simpa [filterMap,h] using aux game.initial 0 path
  | some d =>
    cases pick : select d with
    | none => simpa [filterMap,h,List.filterMap_cons,ReplayReport.diagnostic,pick]
        using aux game.initial 0 path
    | some => simp [filterMap,h,ReplayReport.diagnostic,pick]

/-- Search for any selected diagnostic, even when earlier checks failed. -/
theorem filterMap_findIssue [DecidableEq S] [Hashable S] [DecidableEq A]
    (select : D → Option F) (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report ∈ p.timeline game path, (report.diagnostic.bind select).isSome)
      limit ((p.filterMap select).findIssue game actions limit) := by
  apply ((p.filterMap select).findIssue_spec game actions limit).transfer
  intro path
  rw [filterMap_diagnose]
  simp [Option.isSome_iff_ne_none]

/-- Every failing accepted input appears, even after earlier failures.
Only the inputs before the reported index must replay successfully. -/
theorem timeline_failed_iff (path : List A) (n : Nat) (s : S) (a : A) (t : S) (es : List E) (d : D) :
    .failed n s a t es d ∈ p.timeline game path ↔
      (∃ prior rest signals, path = prior ++ a :: rest ∧ n = prior.length ∧
        game.replay prior = some ⟨s,signals⟩) ∧
      game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
  have aux (u : S) (i : Nat) (xs : List A) :
      .failed n s a t es d ∈ p.scan game u i [] xs ↔
        (∃ prior rest signals, xs = prior ++ a :: rest ∧ n = i + prior.length ∧
          game.runFrom u prior = some ⟨s,signals⟩) ∧
        game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
    induction xs generalizing u i with
    | nil => simp [scan]
    | cons x xs ih =>
      rw [scan_cons]
      constructor
      · intro mem
        cases step : game.step u x with
        | none => simp [step] at mem
        | some out =>
          have later (h : .failed n s a t es d ∈ p.scan game out.state (i+1) [] xs) :
              (∃ prior rest signals, x :: xs = prior ++ a :: rest ∧ n = i + prior.length ∧
                game.runFrom u prior = some ⟨s,signals⟩) ∧
              game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
            obtain ⟨⟨prior,rest,signals,rfl,rfl,run⟩,hit⟩ := (ih _ _).mp h
            exact ⟨⟨x :: prior,rest,out.signals ++ signals,rfl,by simp; omega,
              by simp [System.runFrom,step,run]⟩,hit⟩
          cases fault : p.step u x out with
          | none => exact later (by simpa [step,fault] using mem)
          | some err =>
            simp only [step,fault,List.mem_cons] at mem
            rcases mem with eq | tail
            · cases eq
              exact ⟨⟨[],xs,[],rfl,rfl,rfl⟩,step,fault⟩
            · exact later tail
      · rintro ⟨⟨prior,rest,signals,eq,pos,run⟩,hit,bad⟩
        cases prior with
        | nil =>
          simp [System.runFrom] at run
          simp at eq pos
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨rfl,rfl⟩ := run
          simp [pos,hit,bad]
        | cons y ys =>
          simp at eq pos
          obtain ⟨rfl,rfl⟩ := eq
          cases step : game.step u x with
          | none => simp [System.runFrom,step] at run
          | some out =>
            cases tail : game.runFrom out.state ys with
            | none => simp [System.runFrom,step,tail] at run
            | some last =>
              simp [System.runFrom,step,tail] at run
              have mem := (ih out.state (i+1)).mpr
                ⟨⟨ys,rest,last.signals,rfl,by omega,by rw [tail,← run.1]⟩,hit,bad⟩
              cases fault : p.step u x out <;> simp [fault,mem]
  rw [timeline,scan_acc]
  cases p.initial game.initial <;> simp [aux,System.replay]

end Gamelib.ReplayAudit
namespace Gamelib.ReplayAudit
variable {S A E D F : Type} (opening : S → List D) (check : S → A → Change S E → List D)

/-- Keep every diagnostic at each observation in order, including duplicates.
An empty list passes the check. -/
def ofLists : ReplayAudit S A E (List D) where
  initial s := batch (opening s)
  step s a out := batch (check s a out)

theorem ofLists_valid (game : System S A E) :
    (ofLists opening check).Valid game ↔ opening game.initial = [] ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → check s a out = [] := by
  simp [Valid,ofLists,batch_none]

theorem ofLists_head :
    (ofLists opening check).filterMap List.head? =
      {initial := fun s => (opening s).head?, step := fun s a out => (check s a out).head?} := by
  have head (ds : List D) : (batch ds).bind List.head? = ds.head? := by
    cases ds <;> rfl
  simp [filterMap,ofLists,head]

variable (audit : ReplayAudit S A E (List D)) (select : D → Option F)

/-- Select individual diagnostics before deciding whether to stop at a batch.
Skip batches with no matches and preserve the order of all retained entries. -/
def filterEach : ReplayAudit S A E (List F) :=
  audit.filterMap fun ds => batch (ds.filterMap select)

theorem ofLists_filterEach :
    (ofLists opening check).filterEach select =
      ofLists (fun s => (opening s).filterMap select)
        (fun s a out => (check s a out).filterMap select) := by
  have eq (ds : List D) :
      (batch ds).bind (fun xs => batch (xs.filterMap select)) = batch (ds.filterMap select) := by
    cases ds <;> rfl
  simp [ofLists,filterEach,filterMap,eq]

/-- A shortest witness can select any entry, even after unrelated errors in
the same batch or at an earlier input. -/
theorem filterEach_findIssue (game : System S A E) [DecidableEq S] [Hashable S]
    [DecidableEq A] (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report ∈ audit.timeline game path, ∃ ds, report.diagnostic = some ds ∧
        ∃ d ∈ ds, (select d).isSome)
      limit ((audit.filterEach select).findIssue game actions limit) := by
  unfold filterEach
  apply RouteResult.Spec.transfer (audit.filterMap_findIssue game _ actions limit)
  intro path
  apply and_congr_right
  intro _
  apply exists_congr
  intro report
  cases h : report.diagnostic <;>
    simp [Option.isSome_iff_ne_none,batch_none,List.filterMap_eq_nil_iff]

end Gamelib.ReplayAudit
