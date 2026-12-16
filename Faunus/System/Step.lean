module

public import Faunus.System.State
public import Faunus.Framework.Linearizability

/-!
# The Faunus transition system

Every atomic action of a client (§3.2, §4) or a trusted SMO entity (§3.3), as one
transition of the interleaving semantics. `Step fpOf σ l σ'` means one thread moves the
system from `σ` to `σ'`, emitting the optional trace label `l`.

**Granularity.** Each RDMA operation is one step, plus these modeling assumptions
(documented in `docs/PLAN.md`):

* A client's leaf read (`RDMA_READ` of a whole leaf, plus the KV-items it then fetches) is
  one atomic step: a coherent snapshot. The paper assumes this in §4.3 ("a reader always
  reads a coherent and valid leaf node"). KV-items are immutable, so fetching them later
  would give the same result.
* Allocating and writing an insert's or update's KV-item is one step (`alloc`). The item is
  private until a CAS publishes its pointer.
* An SMO entity's restructuring (reading its locked leaves, moving KV-blocks, refilling free
  blocks, writing new fences) is one step (`smoRestructure`). It happens only while the
  entity holds the node locks *and* has FAA-locked every block of the affected leaves. In
  that window, no other thread can change those leaves (`Faunus.Sys.locked_leaf_frozen`),
  so the paper's sequence of reads and writes has the same effect as one step. Lock
  acquisition (per block) and release (per block) are separate steps, so every interleaving
  of §4.2, Fig. 7 is covered.
* A step only emits a label at invocation, response, and the chosen linearization point.

Retries that change nothing (a read of a wrong leaf, an IDU that sees a locked leaf and
waits) are stutters and are left out. They do not change the set of reachable states.
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec Faunus.Framework

variable {C : ℕ} {K V : Type} [LinearOrder K] (fpOf : K → Fingerprint)

/-- Trace labels of the Faunus system: threads are client numbers. -/
abbrev Lbl (K V : Type) := Label ℕ (Op K V) (Resp V)

/-! ### What a client sees in a leaf snapshot -/

/-- Block `j` of leaf `L` is a *hit* for key `k`: occupied, the fingerprint matches, and the
fetched KV-item has full key `k` (§3.2, read steps i–iii). -/
def IsHit (σ : State C K V) (L : ℕ) (k : K) (j : Fin C) : Prop :=
  (σ.blk L j).free = false ∧ (σ.blk L j).fp = fpOf k ∧
    (σ.items (σ.blk L j).ptr).map Prod.fst = some k

instance (σ : State C K V) (L : ℕ) (k : K) : DecidablePred (IsHit fpOf σ L k) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The first (leftmost) hit for `k` in leaf `L`, if any. -/
def findHit (σ : State C K V) (L : ℕ) (k : K) : Option (Fin C) :=
  if h : ∃ j, IsHit fpOf σ L k j then some (Fin.find _ h) else none

/-- The first free block of leaf `L` (§3.2, insert step ii). -/
def firstFree (σ : State C K V) (L : ℕ) : Option (Fin C) :=
  if h : ∃ j, (σ.blk L j).free = true then some (Fin.find _ h) else none

/-- The value of the KV-item that block `j` of `L` points to. -/
def valAt (σ : State C K V) (L : ℕ) (j : Fin C) : Option V :=
  (σ.items (σ.blk L j).ptr).map Prod.snd

/-- What `read k` returns from a snapshot of `L`. -/
def readResult (σ : State C K V) (L : ℕ) (k : K) : Option V :=
  (findHit fpOf σ L k).bind (valAt σ L)

/-- Leaf `L` is a valid target for key `k`: live, and its fences cover `k`. -/
def Target (σ : State C K V) (L : ℕ) (k : K) : Prop :=
  (σ.leaves L).live = true ∧ (σ.leaves L).fences.Covers k

/-! ### The SMO restructuring step (§3.3)

`Restructure σ σ' e Ls N` says that `σ'` is a correct restructuring of the leaves `Ls`, held
and fully locked by SMO entity `e`, using the freshly allocated leaves `N`. It is a
*specification* that covers every SMO of the paper (split, merge, node release) and any
mixture of them:

* only `Ls ∪ N` change;
* occupied KV-blocks of `Ls` are moved (keeping fingerprint and pointer), never
  duplicated, never lost, and always land in a live leaf whose fences cover their key;
* every free block of `Ls ∪ N` is refilled with a fresh random tag (§4.1, §4.2: "free
  KV-blocks are written with new random values");
* the key space covered by the job's live leaves is preserved, and they stay disjoint;
* every job leaf ends node-locked, with every block locked (new blocks are "written with
  their lock bit on", §3.3).

`Faunus.Sys.split_restructure` shows a concrete split satisfies it. -/
structure Restructure (σ σ' : State C K V) (e : ℕ) (Ls N : Finset ℕ) : Prop where
  frame : ∀ L, L ∉ Ls → L ∉ N → σ'.leaves L = σ.leaves L
  items : σ'.items = σ.items
  clients : σ'.clients = σ.clients
  smos : σ'.smos = Function.update σ.smos e (.unlocking (Ls ∪ N) (allBlocks (Ls ∪ N)))
  next_le : σ.next ≤ σ'.next
  nextLeaf_le : σ.nextLeaf ≤ σ'.nextLeaf
  new_range : ∀ L ∈ N, σ.nextLeaf ≤ L ∧ L < σ'.nextLeaf
  locked : ∀ L ∈ Ls ∪ N, (σ'.leaves L).lock = true ∧ ∀ j, (σ'.blk L j).lock = true
  fresh : ∀ L ∈ Ls ∪ N, ∀ j, (σ'.blk L j).free = true →
    σ.next ≤ (σ'.blk L j).ptr ∧ (σ'.blk L j).ptr < σ'.next
  moved : ∀ L ∈ Ls ∪ N, ∀ j, (σ'.blk L j).free = false →
    ∃ L₀ ∈ Ls, ∃ j₀, (σ.blk L₀ j₀).free = false ∧ (σ.blk L₀ j₀).ptr = (σ'.blk L j).ptr ∧
      (σ.blk L₀ j₀).fp = (σ'.blk L j).fp
  kept : ∀ L₀ ∈ Ls, ∀ j₀, (σ.blk L₀ j₀).free = false →
    ∃ L ∈ Ls ∪ N, ∃ j, (σ'.blk L j).free = false ∧ (σ'.blk L j).ptr = (σ.blk L₀ j₀).ptr
  inj : ∀ L ∈ Ls ∪ N, ∀ j, ∀ L' ∈ Ls ∪ N, ∀ j', (σ'.blk L j).free = false →
    (σ'.blk L' j').free = false → (σ'.blk L j).ptr = (σ'.blk L' j').ptr → L = L' ∧ j = j'
  placed : ∀ L ∈ Ls ∪ N, ∀ j, (σ'.blk L j).free = false →
    (σ'.leaves L).live = true ∧
      ∀ k v, σ.items (σ'.blk L j).ptr = some (k, v) → (σ'.leaves L).fences.Covers k
  cover : ∀ k, (∃ L ∈ Ls, (σ.leaves L).live = true ∧ (σ.leaves L).fences.Covers k) ↔
    (∃ L ∈ Ls ∪ N, (σ'.leaves L).live = true ∧ (σ'.leaves L).fences.Covers k)
  disjoint : ∀ L ∈ Ls ∪ N, ∀ L' ∈ Ls ∪ N, ∀ k, (σ'.leaves L).live = true →
    (σ'.leaves L').live = true → (σ'.leaves L).fences.Covers k →
    (σ'.leaves L').fences.Covers k → L = L'

/-! ### Transitions -/

/-- One atomic step of the system. -/
inductive Step : State C K V → Option (Lbl K V) → State C K V → Prop
  /-- Client `t` invokes `op`. -/
  | invoke (σ : State C K V) (t : ℕ) (op : Op K V) :
      σ.clients t = .idle →
      Step σ (some (.inv t op)) (σ.setPc t (.ready op none))
  /-- Insert/update: allocate and write the new KV-item (§3.2, "during the first RTT … the
  client writes the new KV-item"). -/
  | alloc (σ : State C K V) (t : ℕ) (op : Op K V) (k : K) (v : V) :
      σ.clients t = .ready op none → (op = .insert k v ∨ op = .update k v) →
      Step σ none
        ({ σ with items := Function.update σ.items σ.next (some (k, v)), next := σ.next + 1 }.setPc
          t (.ready op (some σ.next)))
  /-- `read k` on a valid leaf: returns the leftmost hit. Linearization point. -/
  | read (σ : State C K V) (t : ℕ) (k : K) (L : ℕ) :
      σ.clients t = .ready (.read k) none → Target σ L k →
      Step σ (some (.lin t (.read k) (.value (readResult fpOf σ L k))))
        (σ.setPc t (.ret (.read k) (.value (readResult fpOf σ L k))))
  /-- `insert k v` finds `k` already present: canceled (§3.2, insert step i).
  Linearization point. -/
  | insFound (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) :
      σ.clients t = .ready (.insert k v) (some p) → Target σ L k →
      (σ.leaves L).lock = false → findHit fpOf σ L k = some j →
      Step σ (some (.lin t (.insert k v) (.done false)))
        (σ.setPc t (.ret (.insert k v) (.done false)))
  /-- `insert k v` does not find `k` and picks the first free block (§3.2, step ii). -/
  | insTry (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) :
      σ.clients t = .ready (.insert k v) (some p) → Target σ L k →
      (σ.leaves L).lock = false → findHit fpOf σ L k = none → firstFree σ L = some j →
      Step σ none (σ.setPc t (.insCas k v p L j (σ.blk L j)))
  /-- Insert's CAS succeeds (§3.2, step iii). Linearization point. -/
  | insCasOk (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .insCas k v p L j w → σ.blk L j = w →
      Step σ (some (.lin t (.insert k v) (.done true)))
        ((σ.setBlk L j (.occ (fpOf k) p)).setPc t (.dedup k v L))
  /-- Insert's CAS fails: retry from the leaf read, keeping the KV-item. -/
  | insCasFail (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .insCas k v p L j w → σ.blk L j ≠ w →
      Step σ none (σ.setPc t (.ready (.insert k v) (some p)))
  /-- Re-read after insert (§4.5): a second hit for `k` exists to the right of another. -/
  | dedupFound (σ : State C K V) (t : ℕ) (k : K) (v : V) (L : ℕ) (i j : Fin C) :
      σ.clients t = .dedup k v L → i < j → IsHit fpOf σ L k i → IsHit fpOf σ L k j →
      Step σ none (σ.setPc t (.dedupCas k v L j (σ.blk L j)))
  /-- Re-read after insert finds at most one hit for `k`: the insert is complete. -/
  | dedupDone (σ : State C K V) (t : ℕ) (k : K) (v : V) (L : ℕ) :
      σ.clients t = .dedup k v L →
      (∀ i j, IsHit fpOf σ L k i → IsHit fpOf σ L k j → i = j) →
      Step σ none (σ.setPc t (.ret (.insert k v) (.done true)))
  /-- Free the duplicate by CAS, with a fresh refill tag; then re-read again. -/
  | dedupCas (σ : State C K V) (t : ℕ) (k : K) (v : V) (L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .dedupCas k v L j w →
      Step σ none
        (if σ.blk L j = w then
          ({ σ.setBlk L j (.freed σ.next) with next := σ.next + 1 }).setPc t (.dedup k v L)
         else σ.setPc t (.dedup k v L))
  /-- `delete k` finds its hit (§3.2, delete steps i–ii). -/
  | delFound (σ : State C K V) (t : ℕ) (k : K) (L : ℕ) (j : Fin C) :
      σ.clients t = .ready (.delete k) none → Target σ L k → (σ.leaves L).lock = false →
      findHit fpOf σ L k = some j →
      Step σ none (σ.setPc t (.delCas k L j (σ.blk L j)))
  /-- `delete k` finds no hit: nothing to delete. Linearization point. -/
  | delAbsent (σ : State C K V) (t : ℕ) (k : K) (L : ℕ) :
      σ.clients t = .ready (.delete k) none → Target σ L k → (σ.leaves L).lock = false →
      findHit fpOf σ L k = none →
      Step σ (some (.lin t (.delete k) (.done false)))
        (σ.setPc t (.ret (.delete k) (.done false)))
  /-- Delete's CAS succeeds: the block becomes free with a fresh random tag (§3.2, step iii;
  Fig. 3 convention: free bit `1`). Linearization point. -/
  | delCasOk (σ : State C K V) (t : ℕ) (k : K) (L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .delCas k L j w → σ.blk L j = w →
      Step σ (some (.lin t (.delete k) (.done true)))
        (({ σ.setBlk L j (.freed σ.next) with next := σ.next + 1 }).setPc t
          (.ret (.delete k) (.done true)))
  /-- Delete's CAS fails: restart (§3.2, step iii). -/
  | delCasFail (σ : State C K V) (t : ℕ) (k : K) (L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .delCas k L j w → σ.blk L j ≠ w →
      Step σ none (σ.setPc t (.ready (.delete k) none))
  /-- `update k v` finds its hit (§3.2, update steps i–ii). -/
  | updFound (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) :
      σ.clients t = .ready (.update k v) (some p) → Target σ L k →
      (σ.leaves L).lock = false → findHit fpOf σ L k = some j →
      Step σ none (σ.setPc t (.updCas k v p L j (σ.blk L j)))
  /-- `update k v` finds no hit. Linearization point. -/
  | updAbsent (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) :
      σ.clients t = .ready (.update k v) (some p) → Target σ L k →
      (σ.leaves L).lock = false → findHit fpOf σ L k = none →
      Step σ (some (.lin t (.update k v) (.done false)))
        (σ.setPc t (.ret (.update k v) (.done false)))
  /-- Update's CAS succeeds: the block now points to the new KV-item (§3.2, update step iv).
  Linearization point. -/
  | updCasOk (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .updCas k v p L j w → σ.blk L j = w →
      Step σ (some (.lin t (.update k v) (.done true)))
        ((σ.setBlk L j (.occ (fpOf k) p)).setPc t (.ret (.update k v) (.done true)))
  /-- Update's CAS fails: restart, keeping the KV-item. -/
  | updCasFail (σ : State C K V) (t : ℕ) (k : K) (v : V) (p L : ℕ) (j : Fin C) (w : Blk) :
      σ.clients t = .updCas k v p L j w → σ.blk L j ≠ w →
      Step σ none (σ.setPc t (.ready (.update k v) (some p)))
  /-- Client `t` returns the response of its finished operation. -/
  | respond (σ : State C K V) (t : ℕ) (op : Op K V) (r : Resp V) :
      σ.clients t = .ret op r →
      Step σ (some (.res t r)) (σ.setPc t .idle)
  /-- SMO entity `e` acquires the node locks of the live leaves `Ls`, all or nothing.
  Contending entities do not wait; they cancel (§4.4). -/
  | smoAcquire (σ : State C K V) (e : ℕ) (Ls : Finset ℕ) :
      σ.smos e = .idle → Ls.Nonempty →
      (∀ L ∈ Ls, (σ.leaves L).live = true ∧ (σ.leaves L).lock = false) →
      Step σ none ((σ.setLocks Ls true).setSPc e (.locking Ls ∅))
  /-- SMO entity `e` locks one KV-block of a held leaf with `RDMA_FAA (+1)` (§3.3). -/
  | smoLock (σ : State C K V) (e : ℕ) (Ls : Finset ℕ) (done : Finset (ℕ × Fin C)) (L : ℕ)
      (j : Fin C) :
      σ.smos e = .locking Ls done → L ∈ Ls → (L, j) ∉ done →
      Step σ none ((σ.setBlk L j (σ.blk L j).faaInc).setSPc e (.locking Ls (insert (L, j) done)))
  /-- SMO entity `e`, with every block of `Ls` locked, restructures (§3.3). -/
  | smoRestructure (σ σ' : State C K V) (e : ℕ) (Ls N : Finset ℕ) (done : Finset (ℕ × Fin C)) :
      σ.smos e = .locking Ls done → allBlocks Ls ⊆ done → Restructure σ σ' e Ls N →
      Step σ none σ'
  /-- SMO entity `e` unlocks one KV-block with `RDMA_FAA (-1)` (§3.3). -/
  | smoUnlock (σ : State C K V) (e : ℕ) (Ls : Finset ℕ) (rem : Finset (ℕ × Fin C)) (L : ℕ)
      (j : Fin C) :
      σ.smos e = .unlocking Ls rem → (L, j) ∈ rem →
      Step σ none ((σ.setBlk L j (σ.blk L j).faaDec).setSPc e (.unlocking Ls (rem.erase (L, j))))
  /-- SMO entity `e`, with every block unlocked, releases its node locks (§3.3). -/
  | smoRelease (σ : State C K V) (e : ℕ) (Ls : Finset ℕ) :
      σ.smos e = .unlocking Ls ∅ →
      Step σ none ((σ.setLocks Ls false).setSPc e .idle)

/-! ### Executions -/

/-- `Reach fpOf P σ tr`: `σ` is reachable from `init` by an execution with trace `tr`, all of
whose states (including the first and the last) satisfy `P`. `P := fun _ => True` gives
all executions. -/
inductive Reach (P : State C K V → Prop) : State C K V → List (Lbl K V) → Prop
  | init : P init → Reach P init []
  | step {σ σ' : State C K V} {tr : List (Lbl K V)} {l : Option (Lbl K V)} :
      Reach P σ tr → Step fpOf σ l σ' → P σ' → Reach P σ' (tr ++ l.toList)

theorem Reach.prop {P : State C K V → Prop} {σ : State C K V} {tr : List (Lbl K V)}
    (h : Reach fpOf P σ tr) : P σ := by
  cases h <;> assumption

end Faunus.Sys

end
