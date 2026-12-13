module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic

/-!
# Sequential specification of the KV-store

The abstract object that Faunus implements: a finite partial map from keys to values, with
the four client operations of §3.2. The correctness theorem (Week 4) states that every
concurrent execution of Faunus, with any number of clients, is linearizable with respect to
this specification.

Behavior on a missing or present key, as described in the paper:

* `insert k v`: if `k` is present, the insert "is canceled" (§3.2, insert step i); otherwise
  it adds `k ↦ v`.
* `delete k`: removes `k` if present. The paper does not say what happens on a miss; we
  report `false` and change nothing.
* `update k v`: replaces the value of a present key. On a miss we report `false` and change
  nothing (no full-key hit, §3.2, update step ii).
* `read k`: returns the current value, if any.

**Open point (see `docs/PLAN.md`).** §4.5 lets two concurrent inserts of the same key both
succeed. If the strict insert-if-absent spec turns out to be unachievable, Week 4 will
replace `insert` with a weaker variant here.
-/

@[expose] public section

namespace Faunus.Spec

/-- Abstract KV-store state. -/
abbrev KVMap (K V : Type) := K → Option V

/-- The empty store. -/
def KVMap.empty {K V : Type} : KVMap K V := fun _ => none

/-- Client operations (§3.2). Range queries are left out: §3.2 derives them from `read` plus
leaf-list traversal, and they come with no stronger guarantee. -/
inductive Op (K V : Type) where
  | read (k : K)
  | insert (k : K) (v : V)
  | delete (k : K)
  | update (k : K) (v : V)
  deriving DecidableEq, Repr

/-- Responses: a read returns the value it found; a mutation reports whether it took effect. -/
inductive Resp (V : Type) where
  | value (v : Option V)
  | done (ok : Bool)
  deriving DecidableEq, Repr

namespace Op

variable {K V : Type}

/-- The key an operation acts on. -/
def key : Op K V → K
  | read k | insert k _ | delete k | update k _ => k

/-- Read is the only operation that never writes. -/
def IsMutator : Op K V → Prop
  | read _ => False
  | _ => True

variable [DecidableEq K]

/-- Sequential semantics: the response and the new state. -/
def step : Op K V → KVMap K V → Resp V × KVMap K V
  | read k, m => (.value (m k), m)
  | insert k v, m =>
    match m k with
    | some _ => (.done false, m)
    | none => (.done true, Function.update m k (some v))
  | delete k, m =>
    match m k with
    | some _ => (.done true, Function.update m k none)
    | none => (.done false, m)
  | update k v, m =>
    match m k with
    | some _ => (.done true, Function.update m k (some v))
    | none => (.done false, m)

/-- **Frame property:** an operation changes at most the entry of its own key. Operations on
different keys therefore commute. Week 4 uses this to linearize operations on different
leaves independently. -/
theorem step_frame (op : Op K V) (m : KVMap K V) {k' : K} (h : k' ≠ op.key) :
    (op.step m).2 k' = m k' := by
  cases op <;> simp only [key] at h <;> simp only [step] <;>
    split <;> simp [Function.update_of_ne h]

@[simp] theorem step_read (k : K) (m : KVMap K V) :
    (read k).step m = (.value (m k), m) := rfl

theorem read_preserves (k : K) (m : KVMap K V) : ((read k : Op K V).step m).2 = m := rfl

theorem step_insert_absent {k : K} {m : KVMap K V} (h : m k = none) (v : V) :
    (insert k v).step m = (.done true, Function.update m k (some v)) := by
  simp [step, h]

theorem step_insert_present {k : K} {m : KVMap K V} {v₀ : V} (h : m k = some v₀) (v : V) :
    (insert k v).step m = (.done false, m) := by
  simp [step, h]

theorem step_delete_present {k : K} {m : KVMap K V} {v₀ : V} (h : m k = some v₀) :
    (delete k : Op K V).step m = (.done true, Function.update m k none) := by
  simp [step, h]

theorem step_delete_absent {k : K} {m : KVMap K V} (h : m k = none) :
    (delete k : Op K V).step m = (.done false, m) := by
  simp [step, h]

theorem step_update_present {k : K} {m : KVMap K V} {v₀ : V} (h : m k = some v₀) (v : V) :
    (update k v).step m = (.done true, Function.update m k (some v)) := by
  simp [step, h]

theorem step_update_absent {k : K} {m : KVMap K V} (h : m k = none) (v : V) :
    (update k v).step m = (.done false, m) := by
  simp [step, h]

/-- Reading a key right after successfully inserting it returns the inserted value. -/
theorem read_after_insert {k : K} {m : KVMap K V} (h : m k = none) (v : V) :
    ((read k).step ((insert k v).step m).2).1 = .value (some v) := by
  simp [step, h]

/-- Reading a key right after deleting it returns nothing. -/
theorem read_after_delete (k : K) (m : KVMap K V) :
    ((read k).step ((delete k : Op K V).step m).2).1 = (.value none : Resp V) := by
  simp only [step]; split <;> simp_all

/-- Operations on different keys commute: same final state, same responses. -/
theorem step_comm (op₁ op₂ : Op K V) (h : op₁.key ≠ op₂.key) (m : KVMap K V) :
    (op₂.step (op₁.step m).2).2 = (op₁.step (op₂.step m).2).2 ∧
    (op₁.step m).1 = (op₁.step (op₂.step m).2).1 ∧
    (op₂.step m).1 = (op₂.step (op₁.step m).2).1 := by
  cases op₁ <;> cases op₂ <;> simp only [key] at h <;>
    simp only [step] <;> (repeat' split) <;>
    simp_all [Function.update_comm h, Function.update_of_ne (Ne.symm h)]

end Op

/-- Run a sequence of operations from a state: all responses in order, and the final state. -/
def run {K V : Type} [DecidableEq K] : List (Op K V) → KVMap K V → List (Resp V) × KVMap K V
  | [], m => ([], m)
  | op :: ops, m =>
    let (r, m') := op.step m
    let (rs, m'') := run ops m'
    (r :: rs, m'')

@[simp] theorem run_nil {K V : Type} [DecidableEq K] (m : KVMap K V) :
    run [] m = ([], m) := rfl

theorem run_cons {K V : Type} [DecidableEq K] (op : Op K V) (ops : List (Op K V))
    (m : KVMap K V) :
    run (op :: ops) m = ((op.step m).1 :: (run ops (op.step m).2).1,
      (run ops (op.step m).2).2) := rfl

theorem run_append {K V : Type} [DecidableEq K] (ops₁ ops₂ : List (Op K V)) (m : KVMap K V) :
    run (ops₁ ++ ops₂) m =
      ((run ops₁ m).1 ++ (run ops₂ (run ops₁ m).2).1, (run ops₂ (run ops₁ m).2).2) := by
  induction ops₁ generalizing m with
  | nil => rfl
  | cons op ops ih => simp [run_cons, ih]

end Faunus.Spec

end
