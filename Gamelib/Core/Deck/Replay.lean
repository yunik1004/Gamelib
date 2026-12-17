import Gamelib.Core.Deck.Index

/-! Replay draws by remaining position and encode requested card sequences. -/

namespace Gamelib.Deck

variable {A : Type}

structure Deal (A : Type) where
  drawn : List A
  remaining : List A
  deriving Repr, DecidableEq

/-- Tickets index the remaining deck at each step. Use xs.zipIdx to retain
the original position of each occurrence. -/
def deal (xs : List A) : List Nat → Option (Deal A)
  | [] => some ⟨[],xs⟩
  | i :: rest => do
    let x ← xs[i]?
    let tail ← deal (xs.eraseIdx i) rest
    return ⟨x :: tail.drawn,tail.remaining⟩

/-- Report the first invalid draw as (draw index, supplied ticket). -/
def firstInvalid (size : Nat) (tickets : List Nat) :=
  (tickets.zipIdx.find? fun (ticket,i) => size ≤ i + ticket).map Prod.swap

private theorem extract_perm {xs : List A} {i : Nat} {x : A} (h : xs[i]? = some x) :
    (x :: xs.eraseIdx i).Perm xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => simp at h; subst x; simp
    | succ i =>
      rw [List.eraseIdx_cons_succ]
      exact (List.Perm.swap y x _).trans ((ih (by simpa using h : ys[i]? = some x)).cons y)

theorem deal_spec {xs : List A} {tickets : List Nat} {d : Deal A}
    (hit : deal xs tickets = some d) :
    (d.drawn ++ d.remaining).Perm xs ∧ d.remaining.Sublist xs ∧
    d.drawn.length = tickets.length ∧ d.remaining.length + tickets.length = xs.length := by
  induction tickets generalizing xs d with
  | nil => simp [deal] at hit; subst d; simp
  | cons i rest ih =>
    cases h : xs[i]? with
    | none => simp [deal,h] at hit
    | some x =>
      cases eq : deal (xs.eraseIdx i) rest with
      | none => simp [deal,h,eq] at hit
      | some tail =>
        simp [deal,h,eq] at hit
        subst d
        obtain ⟨perm,sub,len,size⟩ := ih eq
        have lt := (List.getElem?_eq_some_iff.mp h).choose
        rw [List.length_eraseIdx,ite_eq_left lt] at size
        exact ⟨(perm.cons x).trans (extract_perm h),sub.trans (List.eraseIdx_sublist xs i),
          by simp [len],by simp; omega⟩

theorem deal_iff (xs : List A) (tickets : List Nat) :
    (deal xs tickets).isSome ↔ ∀ i t, tickets[i]? = some t → i + t < xs.length := by
  induction tickets generalizing xs with
  | nil => simp [deal]
  | cons t rest ih =>
    cases h : xs[t]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      simp [deal,h]
      exact ⟨0,t,by simp,by omega⟩
    | some x =>
      have lt := (List.getElem?_eq_some_iff.mp h).choose
      have step := ih (xs.eraseIdx t)
      rw [List.length_eraseIdx,ite_eq_left lt] at step
      simp only [deal,h,Option.bind_eq_bind,Option.bind_some]
      constructor
      · intro yes i j e
        have valid := step.mp (by cases he : deal (xs.eraseIdx t) rest <;> simp_all)
        cases i with
        | zero => simp at e; omega
        | succ i =>
          have := valid i j (by simpa using e)
          omega
      · intro all
        have valid := step.mpr (by
          intro i j e
          have := all (i+1) j (by simpa using e)
          omega)
        cases he : deal (xs.eraseIdx t) rest <;> simp_all

theorem firstInvalid_none_iff (xs : List A) (tickets : List Nat) :
    firstInvalid xs.length tickets = none ↔ (deal xs tickets).isSome := by
  rw [deal_iff]
  simp [firstInvalid,List.find?_eq_none,List.mem_zipIdx_iff_getElem?]
  grind

theorem firstInvalid_spec {size i t : Nat} {tickets : List Nat}
    (bad : firstInvalid size tickets = some (i,t)) :
    tickets[i]? = some t ∧ size ≤ i+t ∧
      ∀ j u, j < i → tickets[j]? = some u → j+u < size := by
  obtain ⟨⟨ticket,index⟩,hit,eq⟩ := Option.map_eq_some_iff.mp bad
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨outside,k,h,atK,prior⟩ := List.find?_eq_some_iff_getElem.mp hit
  simp [List.getElem_zipIdx] at atK
  obtain ⟨rfl,rfl⟩ := atK
  refine ⟨List.getElem?_eq_getElem _,of_decide_eq_true outside,?_⟩
  intro j u lt get
  have ok := prior j lt
  simp [List.getElem_zipIdx] at ok
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp get
  exact ok

/-- Encode a requested order. With equal values, choose the first remaining copy. -/
def ticketsFor [DecidableEq A] (xs : List A) : List A → Option (List Nat)
  | [] => some []
  | x :: rest => do
    let i := xs.idxOf x
    if i < xs.length then
      return i :: (← ticketsFor (xs.eraseIdx i) rest)
    else none

theorem ticketsFor_sound [DecidableEq A] {xs wanted : List A} {tickets : List Nat}
    (hit : ticketsFor xs wanted = some tickets) :
    ∃ d, deal xs tickets = some d ∧ d.drawn = wanted := by
  induction wanted generalizing xs tickets with
  | nil => simp [ticketsFor] at hit; subst tickets; exact ⟨⟨[],xs⟩,rfl,rfl⟩
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · cases next : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest with
      | none => simp [ticketsFor,lt,next] at hit
      | some tail =>
        simp [ticketsFor,lt,next] at hit
        subst tickets
        obtain ⟨d,run,rfl⟩ := ih next
        exact ⟨⟨x::d.drawn,d.remaining⟩,by
          simp [deal,List.getElem?_eq_getElem lt,List.getElem_idxOf lt,run],rfl⟩
    · simp [ticketsFor,lt] at hit

theorem ticketsFor_deal [DecidableEq A] {xs : List A} {tickets : List Nat} {d : Deal A}
    (distinct : xs.Nodup) (hit : deal xs tickets = some d) :
    ticketsFor xs d.drawn = some tickets := by
  induction tickets generalizing xs d with
  | nil => simp [deal] at hit; subst d; rfl
  | cons i rest ih =>
    cases h : xs[i]? with
    | none => simp [deal,h] at hit
    | some x =>
      cases eq : deal (xs.eraseIdx i) rest with
      | none => simp [deal,h,eq] at hit
      | some tail =>
        simp [deal,h,eq] at hit
        subst d
        obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
        simp [ticketsFor,distinct.idxOf_getElem i lt,lt,ih (distinct.eraseIdx i) eq]

/-- Splitting a replay at any turn preserves the draw order and final deck. -/
theorem deal_append (xs : List A) (first rest : List Nat) :
    deal xs (first ++ rest) = (do
      let a ← deal xs first
      let b ← deal a.remaining rest
      return ⟨a.drawn ++ b.drawn,b.remaining⟩) := by
  induction first generalizing xs with
  | nil => cases h : deal xs rest <;> simp [deal,h]
  | cons i tickets ih =>
    cases h : xs[i]? <;> simp [deal,h,ih]
    cases t : deal (xs.eraseIdx i) tickets <;> simp
    rename_i a
    cases deal a.remaining rest <;> rfl

theorem eraseIdx_map {B : Type} (f : A → B) (xs : List A) (i : Nat) :
    (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_eraseIdx]
  split <;> rfl

theorem deal_map {B : Type} (f : A → B) (xs : List A) (tickets : List Nat) :
    deal (xs.map f) tickets = (deal xs tickets).map fun d =>
      ⟨d.drawn.map f,d.remaining.map f⟩ := by
  induction tickets generalizing xs with
  | nil => rfl
  | cons i rest ih =>
    cases h : xs[i]? <;> simp [deal,h,eraseIdx_map,ih]
    cases t : deal (xs.eraseIdx i) rest <;> simp

/-- Position logs identify the exact tickets even when the cards carry no equality test. -/
theorem recover_tickets {xs : List A} {tickets : List Nat} {d : Deal (A × Nat)}
    (hit : deal xs.zipIdx tickets = some d) :
    ticketsFor (List.range xs.length) (d.drawn.map Prod.snd) = some tickets := by
  have replay := deal_map Prod.snd xs.zipIdx tickets
  rw [hit,List.zipIdx_map_snd,← List.range_eq_range'] at replay
  exact ticketsFor_deal List.nodup_range replay

private def invalidFrom (size i : Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | t :: ts => if size ≤ i+t then some (i,t) else invalidFrom size (i+1) ts

private theorem invalidFrom_eq (size i : Nat) (tickets : List Nat) :
    invalidFrom size i tickets =
      ((tickets.zipIdx i).find? fun (t,j) => size ≤ j+t).map Prod.swap := by
  induction tickets generalizing i with
  | nil => rfl
  | cons t ts ih =>
    by_cases bad : size ≤ i+t <;> simp [invalidFrom,List.zipIdx_cons,bad,ih]

private def firstInvalidImpl (size : Nat) (ts : List Nat) := invalidFrom size 0 ts

@[csimp] private theorem firstInvalid_fast : firstInvalid = firstInvalidImpl := by
  funext size tickets
  exact (invalidFrom_eq size 0 tickets).symm

private def replay (xs acc : List A) (i : Nat) : List Nat → Except (Nat × Nat) (Deal A)
  | [] => .ok ⟨acc.reverse,xs⟩
  | t :: ts =>
    match xs[t]? with
    | none => .error (i,t)
    | some x => replay (xs.eraseIdx t) (x :: acc) (i+1) ts

private def indexedReplay (deck : Index A) (acc : List A) (i : Nat) :
    List Nat → Except (Nat × Nat) (Deal A)
  | [] => .ok ⟨acc.reverse,deck.toList⟩
  | t :: ts =>
    match deck.draw? t with
    | none => .error (i,t)
    | some (x,next) => indexedReplay next (x :: acc) (i+1) ts

private theorem indexedReplay_eq (deck : Index A) (acc : List A) (i : Nat) (ts : List Nat) :
    indexedReplay deck acc i ts = replay deck.toList acc i ts := by
  induction ts generalizing deck acc i with
  | nil => rfl
  | cons t ts ih =>
    rw [indexedReplay,replay]
    cases h : deck.draw? t with
    | none =>
      have bad := (deck.draw?_none_iff t).mp h
      rw [← deck.length_toList] at bad
      rw [List.getElem?_eq_none_iff.mpr bad]
    | some step =>
      obtain ⟨x,next⟩ := step
      obtain ⟨lookup,rest,_⟩ := Index.draw?_result h
      rw [lookup]
      exact (ih next (x :: acc) (i+1)).trans (by rw [rest])

-- Use the original list as a traversal budget. Drop one cell per skipped
-- position. A run of front draws costs no budget and never builds an index.
private def adaptiveReplay (fuel xs acc : List A) (i : Nat) :
    List Nat → Except (Nat × Nat) (Deal A)
  | [] => .ok ⟨acc.reverse,xs⟩
  | t :: ts =>
    match xs[t]? with
    | none => .error (i,t)
    | some x =>
      let rest := xs.eraseIdx t
      if t != 0 && fuel[t-1]?.isNone && !ts.isEmpty then
        indexedReplay (prepare rest) (x :: acc) (i+1) ts
      else adaptiveReplay (fuel.drop t) rest (x :: acc) (i+1) ts

private theorem adaptiveReplay_eq (fuel xs acc : List A) (i : Nat) (ts : List Nat) :
    adaptiveReplay fuel xs acc i ts = replay xs acc i ts := by
  induction ts generalizing fuel xs acc i with
  | nil => rfl
  | cons t ts ih =>
    rw [adaptiveReplay,replay]
    cases h : xs[t]? with
    | none => rfl
    | some x =>
      dsimp only
      split
      · rw [indexedReplay_eq,toList_prepare]
      · exact ih _ _ _ _

/-- Draw in ticket order. On the first invalid draw, report its zero-based
index and supplied ticket. The result never exposes a partially drawn hand. -/
def dealChecked (xs : List A) (tickets : List Nat) : Except (Nat × Nat) (Deal A) :=
  adaptiveReplay xs xs [] 0 tickets

private theorem replay_eq (xs acc : List A) (i : Nat) (tickets : List Nat) :
    (replay xs acc i tickets).toOption =
      (deal xs tickets).map fun d => ⟨acc.reverse ++ d.drawn,d.remaining⟩ := by
  induction tickets generalizing xs acc i with
  | nil => simp [deal,replay,Except.toOption]
  | cons t ts ih =>
    cases h : xs[t]? with
    | none => simp [deal,replay,h,Except.toOption]
    | some x =>
      rw [replay,h]
      dsimp only
      rw [ih]
      cases eq : deal (xs.eraseIdx t) ts <;> simp [deal,h,eq]

theorem dealChecked_toOption (xs : List A) (tickets : List Nat) :
    (dealChecked xs tickets).toOption = deal xs tickets := by
  simpa [dealChecked,adaptiveReplay_eq] using replay_eq xs [] 0 tickets

private def dealImpl (xs : List A) (ts : List Nat) := (dealChecked xs ts).toOption

@[csimp] private theorem deal_fast : @deal = @dealImpl := by
  funext A xs tickets
  exact (dealChecked_toOption xs tickets).symm

private theorem replay_error (xs acc : List A) (i : Nat) (tickets : List Nat) (failure : Nat × Nat) :
    replay xs acc i tickets = .error failure ↔
      invalidFrom (xs.length+i) i tickets = some failure := by
  induction tickets generalizing xs acc i with
  | nil => simp [replay,invalidFrom]
  | cons t ts ih =>
    cases h : xs[t]? with
    | none =>
      have bad := List.getElem?_eq_none_iff.mp h
      simp [replay,invalidFrom,h,show xs.length+i ≤ i+t by omega]
    | some x =>
      have lt := (List.getElem?_eq_some_iff.mp h).choose
      have size : (xs.eraseIdx t).length + (i+1) = xs.length+i := by
        rw [List.length_eraseIdx,ite_eq_left lt]
        omega
      simp [replay,invalidFrom,h,show ¬ xs.length+i ≤ i+t by omega,ih,size]

theorem dealChecked_error_iff (xs : List A) (tickets : List Nat) (failure : Nat × Nat) :
    dealChecked xs tickets = .error failure ↔ firstInvalid xs.length tickets = some failure := by
  rw [dealChecked,adaptiveReplay_eq,replay_error,Nat.add_zero,firstInvalid_fast,firstInvalidImpl]

/-- A requested sequence can be encoded exactly when the deck has enough
copies of every value. The order of the requests does not affect feasibility. -/
theorem ticketsFor_iff [DecidableEq A] (xs wanted : List A) :
    (ticketsFor xs wanted).isSome ↔ ∀ x, wanted.count x ≤ xs.count x := by
  induction wanted generalizing xs with
  | nil => simp [ticketsFor]
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · have hit : xs[xs.idxOf x]? = some x :=
        List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
      have counts (y : A) := (extract_perm hit).count_eq y
      have step : (ticketsFor xs (x :: rest)).isSome =
          (ticketsFor (xs.eraseIdx (xs.idxOf x)) rest).isSome := by
        cases h : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest <;> simp [ticketsFor,lt,h]
      rw [step,ih]
      apply forall_congr'
      intro y
      rw [← counts y,List.count_cons,List.count_cons]
      omega
    · have miss : x ∉ xs := mt List.idxOf_lt_length_iff.mpr lt
      have bad : ¬ ∀ y, (x :: rest).count y ≤ xs.count y := by
        intro all
        have := all x
        simp [List.count_eq_zero_of_not_mem miss] at this
      simp [ticketsFor,lt,bad]

private def encode [DecidableEq A] (xs : List A) (acc : List Nat) : List A → Option (List Nat)
  | [] => some acc.reverse
  | x :: rest =>
    let i := xs.idxOf x
    if xs[i]?.isSome then encode (xs.eraseIdx i) (i :: acc) rest else none

private theorem encode_eq [DecidableEq A] (xs : List A) (acc : List Nat) (wanted : List A) :
    encode xs acc wanted = (ticketsFor xs wanted).map (acc.reverse ++ ·) := by
  induction wanted generalizing xs acc with
  | nil => simp [encode,ticketsFor]
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · cases h : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest <;>
        simp [encode,ticketsFor,lt,ih,h]
    · simp [encode,ticketsFor,lt]

private def ticketsImpl [DecidableEq A] (xs wanted : List A) := encode xs [] wanted

@[csimp] private theorem ticketsFor_fast : @ticketsFor = @ticketsImpl := by
  funext A inst xs wanted
  simpa [ticketsImpl] using (encode_eq xs [] wanted).symm

/-- Choosing the first available copy never rules out a realizable draw order. -/
theorem ticketsFor_exists_iff [DecidableEq A] (xs wanted : List A) :
    (ticketsFor xs wanted).isSome ↔
      ∃ ts d, deal xs ts = some d ∧ d.drawn = wanted := by
  constructor
  · intro ok
    obtain ⟨ts,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨ts,ticketsFor_sound h⟩
  · rintro ⟨ts,d,h,rfl⟩
    rw [ticketsFor_iff]
    intro x
    rw [← (deal_spec h).1.count_eq x,List.count_append]
    omega

end Gamelib.Deck
