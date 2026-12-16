module

public import Mathlib.Data.List.Basic

/-!
# Histories and linearizability

A generic, system-independent definition of linearizability (Herlihy & Wing), in the
*linearization-point* form:

* A **history** is a sequence of `inv t op` (thread `t` invokes `op`) and `res t r`
  (thread `t` receives response `r`) events.
* A history `h` is **linearizable** with respect to a sequential specification
  `step : Op → S → Resp × S` from `init` iff `h` can be extended to a trace `tr` by
  inserting `lin t op r` events such that
  1. erasing the `lin` events from `tr` gives back `h`;
  2. for every thread, its events in `tr` follow the pattern
     `(inv op · lin op r · res r)*`, optionally followed by `inv op` or `inv op · lin op r`.
     So each completed operation has exactly one linearization point between its invocation
     and response, carrying the response that was actually returned. A pending operation
     has at most one;
  3. the `lin` events, in order, form a legal sequential run of the specification from
     `init`, with exactly the recorded responses.

This is the standard characterization: the order of the `lin` events is the sequential
witness. Real-time order is respected automatically, because each `lin` lies inside its
operation's interval. Pending operations are completed or dropped according to whether
they have a `lin` event.
-/

@[expose] public section

namespace Faunus.Framework

/-- Trace events. `lin` events are linearization points; they are not part of the history. -/
inductive Label (Tid Op Resp : Type) where
  | inv (t : Tid) (op : Op)
  | lin (t : Tid) (op : Op) (r : Resp)
  | res (t : Tid) (r : Resp)
  deriving DecidableEq

variable {Tid Op Resp S : Type}

namespace Label

/-- The event is observable (an invocation or a response). -/
def IsHist : Label Tid Op Resp → Bool
  | .lin .. => false
  | _ => true

/-- The linearized operation of a `lin` event. -/
def linOf? : Label Tid Op Resp → Option (Op × Resp)
  | .lin _ op r => some (op, r)
  | _ => none

end Label

/-- The history of a trace: its invocations and responses. -/
def history (tr : List (Label Tid Op Resp)) : List (Label Tid Op Resp) :=
  tr.filter Label.IsHist

/-- The linearized operations of a trace, in order. -/
def lins (tr : List (Label Tid Op Resp)) : List (Op × Resp) :=
  tr.filterMap Label.linOf?

/-- Per-thread phase of the pattern in condition 2. -/
inductive Phase (Op Resp : Type) where
  | idle
  | pending (op : Op)
  | linearized (op : Op) (r : Resp)
  deriving DecidableEq

theorem lins_append (tr tr' : List (Label Tid Op Resp)) :
    lins (tr ++ tr') = lins tr ++ lins tr' := by
  simp [lins, List.filterMap_append]

section Spec

variable [DecidableEq Resp]

/-- Run a sequence of linearized operations through the specification, checking every
recorded response. Returns the final state, or `none` if some response is wrong. -/
def runLins (step : Op → S → Resp × S) : S → List (Op × Resp) → Option S
  | s, [] => some s
  | s, (op, r) :: rest => if (step op s).1 = r then runLins step (step op s).2 rest else none

/-- Condition 3: the linearized operations form a legal sequential run. -/
def Legal (step : Op → S → Resp × S) (init : S) (ls : List (Op × Resp)) : Prop :=
  (runLins step init ls).isSome

/-! ### Lemmas for building linearizability proofs incrementally -/

theorem runLins_append (step : Op → S → Resp × S) (s : S) (ls ls' : List (Op × Resp)) :
    runLins step s (ls ++ ls') = (runLins step s ls).bind (fun s' => runLins step s' ls') := by
  induction ls generalizing s with
  | nil => rfl
  | cons p ls ih =>
    obtain ⟨op, r⟩ := p
    simp only [List.cons_append, runLins]
    split_ifs <;> simp [ih]

/-- Appending a `lin` event whose response is what the specification returns. -/
theorem runLins_snoc (step : Op → S → Resp × S) (s s' : S) (ls : List (Op × Resp))
    (h : runLins step s ls = some s') (op : Op) :
    runLins step s (ls ++ [(op, (step op s').1)]) = some (step op s').2 := by
  rw [runLins_append, h]
  simp [runLins]

end Spec

section Threads

variable [DecidableEq Tid] [DecidableEq Op] [DecidableEq Resp]

/-- One step of thread `t`'s pattern automaton. `none` means the pattern was violated. -/
def advance (t : Tid) : Option (Phase Op Resp) → Label Tid Op Resp → Option (Phase Op Resp)
  | none, _ => none
  | some ph, .inv t' op =>
    if t' = t then (match ph with | .idle => some (.pending op) | _ => none) else some ph
  | some ph, .lin t' op r =>
    if t' = t then
      (match ph with
       | .pending op' => if op' = op then some (.linearized op r) else none
       | _ => none)
    else some ph
  | some ph, .res t' r =>
    if t' = t then
      (match ph with
       | .linearized _ r' => if r' = r then some .idle else none
       | _ => none)
    else some ph

/-- The phase of thread `t` after the trace, if the trace respects its pattern. -/
def phaseAfter (t : Tid) (tr : List (Label Tid Op Resp)) : Option (Phase Op Resp) :=
  tr.foldl (advance t) (some .idle)

/-- Condition 2: every thread follows the invoke / linearize / respond pattern. -/
def WellLinearized (tr : List (Label Tid Op Resp)) : Prop :=
  ∀ t, (phaseAfter t tr).isSome

/-- **Linearizability** of a history `h` with respect to the sequential specification
`step` started in `init`. -/
def Linearizable (step : Op → S → Resp × S) (init : S) (h : List (Label Tid Op Resp)) :
    Prop :=
  ∃ tr, history tr = h ∧ WellLinearized tr ∧ Legal step init (lins tr)

theorem phaseAfter_append (t : Tid) (tr : List (Label Tid Op Resp)) (l : Label Tid Op Resp) :
    phaseAfter t (tr ++ [l]) = advance t (phaseAfter t tr) l := by
  simp [phaseAfter, List.foldl_append]

end Threads

end Faunus.Framework

end
