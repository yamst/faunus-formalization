module

public import Mathlib.Logic.Function.Basic
public import Faunus.Layout.KVBlock

/-!
# One-sided RDMA verbs on memory-server words (paper §2)

Compute servers act on memory-server (MS) memory only through one-sided verbs:
`RDMA_READ`, `RDMA_WRITE`, `RDMA_CAS` and `RDMA_FAA`. This file gives their semantics on a
**single 64-bit word**, which is the granularity at which RDMA guarantees atomicity.

A memory is a total map from addresses to words. Each verb is a pure function from a memory
and its arguments to a response (what the issuing client learns) and a new memory.

Multi-word transfers, such as reading a whole leaf, are *not* atomic. The concurrency
semantics (Week 2) model them as sequences of these word-level steps, which can interleave
with other threads' steps.
-/

@[expose] public section

namespace Faunus

/-- Word-granular memory over an address type `α`. -/
abbrev WordMem (α : Type) := α → Word

namespace WordMem

variable {α : Type} [DecidableEq α]

/-- `RDMA_READ` of one word: returns the stored word and leaves memory unchanged. -/
def read (m : WordMem α) (a : α) : Word := m a

/-- `RDMA_WRITE` of one word. -/
def write (m : WordMem α) (a : α) (w : Word) : WordMem α := Function.update m a w

/-- `RDMA_CAS`: atomically compare the word at `a` with `expected`, and if they are equal,
replace it with `new`. Like the hardware verb, it always returns the *old* word, so the
caller can tell success (old = expected) from failure. -/
def cas (m : WordMem α) (a : α) (expected new : Word) : Word × WordMem α :=
  (m a, if m a = expected then Function.update m a new else m)

/-- `RDMA_FAA`: atomically add `d` (mod 2⁶⁴) to the word at `a`, returning the old word.
Unlike CAS, it always succeeds (§3.3). -/
def faa (m : WordMem α) (a : α) (d : Word) : Word × WordMem α :=
  (m a, Function.update m a (m a + d))

/-- A CAS *succeeded* iff the old value it returned equals the expected value. -/
def casSucceeded (old expected : Word) : Prop := old = expected

instance (old expected : Word) : Decidable (casSucceeded old expected) :=
  inferInstanceAs (Decidable (old = expected))

/-! ### Basic lemmas -/

@[simp] theorem write_same (m : WordMem α) (a : α) (w : Word) : m.write a w a = w := by
  simp [write]

@[simp] theorem write_other (m : WordMem α) {a b : α} (h : b ≠ a) (w : Word) :
    m.write a w b = m b := by
  simp [write, Function.update_of_ne h]

@[simp] theorem cas_old (m : WordMem α) (a : α) (e n : Word) : (m.cas a e n).1 = m a := rfl

/-- A CAS whose expected value matches writes the new value. -/
theorem cas_of_eq (m : WordMem α) (a : α) {e : Word} (h : m a = e) (n : Word) :
    m.cas a e n = (e, m.write a n) := by
  simp [cas, h, write]

/-- A CAS whose expected value does not match leaves memory unchanged. -/
theorem cas_of_ne (m : WordMem α) (a : α) {e : Word} (h : m a ≠ e) (n : Word) :
    m.cas a e n = (m a, m) := by
  simp [cas, h]

/-- After a CAS, the cell holds `new` if it succeeded and the old value otherwise. -/
theorem cas_mem_self (m : WordMem α) (a : α) (e n : Word) :
    (m.cas a e n).2 a = if m a = e then n else m a := by
  unfold cas; split_ifs <;> simp

/-- **Frame property:** a CAS only ever touches its own address. -/
@[simp] theorem cas_mem_other (m : WordMem α) {a b : α} (h : b ≠ a) (e n : Word) :
    (m.cas a e n).2 b = m b := by
  unfold cas; split_ifs <;> simp [Function.update_of_ne h]

/-- A successful CAS (by the returned old value) wrote `new`. -/
theorem cas_success_iff (m : WordMem α) (a : α) (e n : Word) :
    casSucceeded (m.cas a e n).1 e ↔ m a = e := Iff.rfl

theorem cas_success_mem (m : WordMem α) (a : α) {e : Word} (h : m a = e) (n : Word) :
    (m.cas a e n).2 = m.write a n := by
  rw [cas_of_eq m a h]

/-- A failed CAS changes nothing. -/
theorem cas_failure_mem (m : WordMem α) (a : α) {e : Word} (h : m a ≠ e) (n : Word) :
    (m.cas a e n).2 = m := by
  rw [cas_of_ne m a h]

@[simp] theorem faa_old (m : WordMem α) (a : α) (d : Word) : (m.faa a d).1 = m a := rfl

@[simp] theorem faa_mem_self (m : WordMem α) (a : α) (d : Word) :
    (m.faa a d).2 a = m a + d := by
  simp [faa]

@[simp] theorem faa_mem_other (m : WordMem α) {a b : α} (h : b ≠ a) (d : Word) :
    (m.faa a d).2 b = m b := by
  simp [faa, Function.update_of_ne h]

/-- `FAA (+1)` followed by `FAA (-1)` on the same address restores the memory (§3.3, unlocking
is symmetric to locking). -/
theorem faa_inc_faa_dec (m : WordMem α) (a : α) :
    ((m.faa a 1).2.faa a (-1)).2 = m := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [faa_mem_self]
    rw [← BitVec.sub_eq_add_neg]
    exact BitVec.add_sub_cancel _ _
  · simp [h]

/-- **SMO locking of a KV-block (§3.3), memory view.** If the block at `a` is unlocked, then
after `FAA (+1)` the cell decodes to the same block with only the lock bit set. -/
theorem faa_lock_decode (m : WordMem α) (a : α) (h : (KVBlock.decode (m a)).lock = false) :
    KVBlock.decode ((m.faa a 1).2 a) = (KVBlock.decode (m a)).setLock := by
  simpa using KVBlock.faa_inc_eq_setLock (m a) h

/-- **SMO unlocking of a KV-block (§3.3), memory view.** -/
theorem faa_unlock_decode (m : WordMem α) (a : α) (h : (KVBlock.decode (m a)).lock = true) :
    KVBlock.decode ((m.faa a (-1)).2 a) = (KVBlock.decode (m a)).clearLock := by
  have hsub : m a + -1 = m a - 1 := (BitVec.sub_eq_add_neg _ _).symm
  simp only [faa_mem_self, hsub]
  exact KVBlock.faa_dec_eq_clearLock (m a) h

/-- **An IDU CAS never succeeds on a locked block.** An IDU's expected value is the word it
read, and it only issues the CAS if that word was unlocked (§3.2, §3.3). If an SMO has
locked the block in the meantime, the CAS fails and memory is unchanged. This is the
mechanism behind scenario 7b of §4.2. -/
theorem idu_cas_fails_on_locked (m : WordMem α) (a : α) {e : Word} (n : Word)
    (he : (KVBlock.decode e).lock = false) (hm : (KVBlock.decode (m a)).lock = true) :
    (m.cas a e n).2 = m := by
  apply cas_failure_mem
  rintro rfl
  simp_all

/-- **IDU–IDU conflicts (§4.1, Fig. 6a).** Two clients read the same word `e` and race to
replace it with different values. Once the first CAS has succeeded with a value `n₁ ≠ e`,
the second CAS fails and leaves memory unchanged. So at most one of the racing IDUs takes
effect, and the loser must retry from a fresh read. -/
theorem cas_race_loser_fails (m : WordMem α) (a : α) {e : Word} (h : m a = e)
    {n₁ : Word} (hn₁ : n₁ ≠ e) (n₂ : Word) :
    let m₁ := (m.cas a e n₁).2
    ¬ casSucceeded (m₁.cas a e n₂).1 e ∧ (m₁.cas a e n₂).2 = m₁ := by
  intro m₁
  have hm₁ : m₁ a = n₁ := by simp [m₁, cas_success_mem m a h]
  exact ⟨by simpa [casSucceeded, hm₁] using hn₁, cas_failure_mem _ _ (by simpa [hm₁]) _⟩

end WordMem

end Faunus

end
