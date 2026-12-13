module

public import Std.Tactic.BVDecide
public import Mathlib.Tactic.Common

/-!
# KV-blocks (paper §3.1, Fig. 3)

A KV-block is the 8-byte leaf entry that represents one key-value pair. It is the unit of
every atomic RDMA operation in Faunus: IDU operations change it with a single `RDMA_CAS`,
and SMOs lock and unlock it with `RDMA_FAA (±1)`.

Fig. 3 gives the fields, from most to least significant:

| bits    | field       | meaning                                                         |
|---------|-------------|-----------------------------------------------------------------|
| 63 … 52 | fingerprint | 12-bit hash of the full key (random when free)                  |
| 51 … 2  | pointer     | 50-bit address of the out-of-place KV-item (random when free)   |
| 1       | free        | `1` = free, `0` = occupied                                      |
| 0       | lock        | set only by SMOs                                                |

The lock bit has to be the least significant bit: §3.3 locks a block by adding `1` and unlocks
it by subtracting `1`. The main results of this file show that this only touches the lock bit,
exactly under the precondition the paper states (the lock bit is clear before `+1`).
-/

@[expose] public section

namespace Faunus

/-- The raw 64-bit memory word that holds a KV-block. -/
abbrev Word := BitVec 64

/-- Width of the fingerprint field. §3.1 relies on [21] to argue that 12 bits are enough. -/
abbrev fpWidth : ℕ := 12

/-- Width of the pointer field (MS identity + offset). -/
abbrev ptrWidth : ℕ := 50

/-- A fingerprint: a short hash of a full key. -/
abbrev Fingerprint := BitVec fpWidth

/-- A pointer to a KV-item stored out-of-place on some memory server. -/
abbrev ItemPtr := BitVec ptrWidth

/-- The decoded view of a KV-block (Fig. 3). -/
structure KVBlock where
  /-- Hash of the full key if occupied; arbitrary (random) if free. -/
  fp : Fingerprint
  /-- Address of the full KV-item if occupied; arbitrary (random) if free. -/
  ptr : ItemPtr
  /-- `true` iff the block is free (the free bit is `1`). -/
  free : Bool
  /-- `true` iff an SMO has locked this block. -/
  lock : Bool
  deriving DecidableEq, Repr

namespace KVBlock

/-- Pack a KV-block into its 64-bit word: `fp ++ ptr ++ free ++ lock`. -/
def encode (b : KVBlock) : Word :=
  b.fp ++ b.ptr ++ BitVec.ofBool b.free ++ BitVec.ofBool b.lock

/-- Unpack a 64-bit word into a KV-block. Every word decodes to some block. -/
def decode (w : Word) : KVBlock where
  fp := w.extractLsb' 52 12
  ptr := w.extractLsb' 2 50
  free := w.getLsbD 1
  lock := w.getLsbD 0

@[simp] theorem decode_fp (w : Word) : (decode w).fp = w.extractLsb' 52 12 := rfl
@[simp] theorem decode_ptr (w : Word) : (decode w).ptr = w.extractLsb' 2 50 := rfl
@[simp] theorem decode_free (w : Word) : (decode w).free = w.getLsbD 1 := rfl
@[simp] theorem decode_lock (w : Word) : (decode w).lock = w.getLsbD 0 := rfl

theorem ext' {a b : KVBlock} (hfp : a.fp = b.fp) (hptr : a.ptr = b.ptr)
    (hfree : a.free = b.free) (hlock : a.lock = b.lock) : a = b := by
  cases a; cases b; simp_all

/-- Decoding inverts encoding. -/
@[simp] theorem decode_encode (b : KVBlock) : decode (encode b) = b := by
  obtain ⟨fp, ptr, free, lock⟩ := b
  apply ext' <;> simp only [decode, encode] <;> bv_decide

/-- Encoding inverts decoding: the layout uses all 64 bits, with no padding. -/
@[simp] theorem encode_decode (w : Word) : encode (decode w) = w := by
  simp only [decode, encode]
  bv_decide

theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

theorem decode_injective : Function.Injective decode :=
  Function.LeftInverse.injective encode_decode

@[simp] theorem encode_inj {a b : KVBlock} : encode a = encode b ↔ a = b :=
  encode_injective.eq_iff

/-! ### Locking and unlocking by fetch-and-add (§3.3)

These proofs avoid `bv_decide`, whose SAT certificates are checked by compiled code (the
axiom `Lean.ofReduceBool`). Instead, the bit fields are reduced to arithmetic on `toNat`,
which `omega` decides in the kernel. `Faunus.AxiomAudit` guards this.
-/

theorem getLsbD_eq_decide (w : Word) (i : ℕ) :
    w.getLsbD i = decide (w.toNat / 2 ^ i % 2 = 1) := by
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Bool.beq_eq_decide_eq]

theorem toNat_extractLsb'_eq (w : Word) (s n : ℕ) :
    (w.extractLsb' s n).toNat = w.toNat / 2 ^ s % 2 ^ n := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem one_toNat : (1 : Word).toNat = 1 := rfl

/-- The block with its lock bit set; this is what an SMO's `RDMA_FAA (+1)` should do. -/
def setLock (b : KVBlock) : KVBlock := { b with lock := true }

/-- The block with its lock bit cleared; this is what `RDMA_FAA (-1)` should do. -/
def clearLock (b : KVBlock) : KVBlock := { b with lock := false }

/-- **§3.3, FAA(+1) locks a block.** If the lock bit is clear, adding `1` to the word sets
the lock bit and leaves the fingerprint, pointer and free bit unchanged: no carry reaches
the other fields. -/
theorem faa_inc_eq_setLock (w : Word) (h : (decode w).lock = false) :
    decode (w + 1) = setLock (decode w) := by
  simp only [decode_lock, getLsbD_eq_decide] at h
  have := w.isLt
  apply ext' <;> simp only [decode, setLock]
  all_goals first
    | (apply BitVec.eq_of_toNat_eq
       simp only [toNat_extractLsb'_eq, BitVec.toNat_add, one_toNat]; simp at h; omega)
    | (simp only [getLsbD_eq_decide, BitVec.toNat_add, one_toNat, decide_eq_decide,
        decide_eq_true_eq]; simp at h; omega)

/-- **§3.3, FAA(-1) unlocks a block.** If the lock bit is set, subtracting `1` clears it and
changes nothing else. -/
theorem faa_dec_eq_clearLock (w : Word) (h : (decode w).lock = true) :
    decode (w - 1) = clearLock (decode w) := by
  simp only [decode_lock, getLsbD_eq_decide] at h
  have := w.isLt
  apply ext' <;> simp only [decode, clearLock]
  all_goals first
    | (apply BitVec.eq_of_toNat_eq
       simp only [toNat_extractLsb'_eq, BitVec.toNat_sub, one_toNat]; simp at h; omega)
    | (simp only [getLsbD_eq_decide, BitVec.toNat_sub, one_toNat, decide_eq_decide,
        decide_eq_false_iff_not]; simp at h; omega)

/-- Locking and then unlocking by fetch-and-add restores the original word. -/
theorem faa_inc_dec (w : Word) : w + 1 - 1 = w := BitVec.add_sub_cancel _ _

/-- **Why the node-grained lock is needed (§3.3).** If two SMOs both did `FAA (+1)` on the
same block, the second addition would carry into the free bit. Any such word works as a
witness; here an occupied, unlocked block becomes "free". The node lock rules this out by
guaranteeing at most one SMO locks a leaf's blocks at a time. -/
theorem faa_double_inc_corrupts :
    ∃ w : Word, (decode w).lock = false ∧ (decode w).free = false ∧
      (decode (w + 1 + 1)).free = true := by
  refine ⟨0, ?_, ?_, ?_⟩ <;> decide

/-- `FAA (+1)` on an *already locked* block always flips the free bit, which corrupts the
block. So locking must happen at most once per block, which is the reason for the node lock. -/
theorem faa_inc_locked_flips_free (w : Word) (h : (decode w).lock = true) :
    (decode (w + 1)).free = !(decode w).free := by
  simp only [decode_lock, decode_free, getLsbD_eq_decide, BitVec.toNat_add, one_toNat] at *
  have := w.isLt
  simp at h
  rw [← decide_not, decide_eq_decide]
  omega

/-! ### Block states used by the protocols -/

/-- An occupied, unlocked block holding `fp` and `ptr`. This is what `insert` writes with
its CAS (§3.2, step iii). -/
def occupied (fp : Fingerprint) (ptr : ItemPtr) : KVBlock :=
  { fp, ptr, free := false, lock := false }

/-- A free, unlocked block whose fingerprint and pointer are the given (random/fresh)
values. This is what `delete` writes with its CAS (§3.2, step iii), and what an SMO writes
into blocks it vacates (§3.3).

Note: the text of §3.2 says delete "changes the free bit to 0", but Fig. 3 and the insert
procedure define `1` as free. We follow Fig. 3: delete sets the free bit (see
`docs/PLAN.md`, "Open questions"). -/
def freed (fp : Fingerprint) (ptr : ItemPtr) : KVBlock :=
  { fp, ptr, free := true, lock := false }

@[simp] theorem occupied_free (fp ptr) : (occupied fp ptr).free = false := rfl
@[simp] theorem occupied_lock (fp ptr) : (occupied fp ptr).lock = false := rfl
@[simp] theorem freed_free (fp ptr) : (freed fp ptr).free = true := rfl
@[simp] theorem freed_lock (fp ptr) : (freed fp ptr).lock = false := rfl

/-- An occupied block is never equal to a free one, whatever the random fields are. So an
insert's CAS (which expects a free word) can never succeed on an occupied word, and vice
versa. -/
theorem occupied_ne_freed (fp ptr fp' ptr') : occupied fp ptr ≠ freed fp' ptr' := by
  simp [occupied, freed]

/-- A locked block never equals an unlocked one. An IDU CAS always expects an unlocked word,
because it expects the value it read, and it only proceeds if that value was unlocked. So
its CAS fails on every block an SMO has locked (§3.3, "via the modifying RDMA_CAS"). -/
theorem locked_ne_unlocked {a b : KVBlock} (ha : a.lock = true) (hb : b.lock = false) :
    a ≠ b := by
  rintro rfl; simp_all

end KVBlock

end Faunus

end
