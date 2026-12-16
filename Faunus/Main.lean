module

public import Faunus.System.Linearization
public import Faunus.System.Progress
public import Faunus.System.Split
public import Faunus.Probability

/-!
# Headline theorems

The main results of the formalization in one place. Each is a restatement of a theorem
proved elsewhere. `docs/PAPER_MAP.md` maps them to the paper.

**The model.** `Faunus.Sys.Step` is the interleaving semantics of any number of clients
(read / insert / delete / update) and trusted SMO entities. `Faunus.Sys.Reach fpOf P σ tr`:
state `σ` is reached from the initial empty tree by an execution with trace `tr`, and every
state on the way satisfies `P`. A crashed thread is one that stops taking steps, so every
result covers crashes.
-/

@[expose] public section

namespace Faunus.Main

open Faunus.Sys Faunus.Spec Faunus.Framework

variable {C : ℕ} {K V : Type} [LinearOrder K] (fpOf : K → Fingerprint)

/-- **Safety.** Every reachable state satisfies the global invariant: well-formed leaves,
disjoint covering fences, every occupied block in the leaf covering its key, no shared item
pointers, and the lock discipline. -/
theorem safety {P : State C K V → Prop} {σ : State C K V} {tr : List (Lbl K V)}
    (h : Reach fpOf P σ tr) : Inv fpOf σ :=
  Inv.reach h

/-- **IDU lock-freedom (§3.3).** In every reachable state, every set lock bit (node or block)
is held by an SMO entity, never by a client. So no client operation ever waits for another
client, even a crashed one. -/
theorem locks_only_smo {P : State C K V → Prop} {σ : State C K V} {tr : List (Lbl K V)}
    (h : Reach fpOf P σ tr) :
    (∀ L, (σ.leaves L).lock = true ↔ ∃ e, L ∈ (σ.smos e).held) ∧
      (∀ L j, (σ.blk L j).lock = true ↔ ∃ e, (L, j) ∈ (σ.smos e).lockedBlocks) :=
  ⟨(Inv.reach h).lock.node, (Inv.reach h).lock.blk⟩

/-- **Linearizability (§4.3).** Every execution in which no two clients concurrently insert
the same key has a linearizable history with respect to the sequential KV-store, started
from the empty store. -/
theorem linearizable [DecidableEq V] {σ : State C K V} {tr : List (Lbl K V)}
    (h : Reach fpOf NCI σ tr) : Linearizable Op.step KVMap.empty (history tr) :=
  Sys.linearizable h

/-- **SMO isolation (§4.2, Fig. 7).** A leaf whose blocks are all FAA-locked by an SMO entity
is not changed by any step of any other thread. -/
theorem smo_isolation {σ σ' : State C K V} {l : Option (Lbl K V)} (h : Inv fpOf σ) {e : ℕ}
    {Ls : Finset ℕ} {done : Finset (ℕ × Fin C)} {L : ℕ} (he : σ.smos e = .locking Ls done)
    (hall : allBlocks Ls ⊆ done) (hL : L ∈ Ls) (hs : Step fpOf σ l σ')
    (hother : σ'.smos e = σ.smos e) : σ'.leaves L = σ.leaves L :=
  locked_leaf_frozen h he hall hL hs hother

/-- **SMO wait-freedom (§4.4).** An active SMO entity always has a step of its own enabled,
and each of its steps strictly decreases its (well-founded) rank. -/
theorem smo_wait_free {σ : State C K V} (h : Inv fpOf σ) {e : ℕ} (hne : σ.smos e ≠ .idle) :
    (∃ σ', Step fpOf σ none σ' ∧ σ'.smos e ≠ σ.smos e) ∧
      ∀ (σ' : State C K V) (l : Option (Lbl K V)), Step fpOf σ l σ' →
        σ'.smos e ≠ σ.smos e → (σ'.smos e).rank < (σ.smos e).rank :=
  ⟨smo_enabled h hne, fun _ _ hs hch => smo_rank_lt hs hne hch⟩

/-- **Client obstruction-freedom.** With no SMO active, a client running alone finishes
`delete` (and likewise `read`, `update`, and `insert` into a leaf with room: see
`Faunus.Sys.solo_read`, `solo_update`, `solo_insert`). -/
theorem delete_obstruction_free {σ : State C K V} (h : Inv fpOf σ) (hq : Quiet σ) {t : ℕ}
    {k : K} (hc : σ.clients t = .ready (.delete k) none) :
    ∃ σ' r, Relation.ReflTransGen (SoloStep fpOf t) σ σ' ∧
      σ'.clients t = .ret (.delete k) r :=
  solo_delete h hq hc

/-- **Random refills (§4.2).** A stale CAS against a freed block succeeds spuriously with
probability `2^-62`. -/
theorem refill_collision (w : Probability.Refill Probability.refillBits) :
    Probability.uniformRefill Probability.refillBits {w} = 1 / 2 ^ 62 :=
  Probability.refill_collision_single w

end Faunus.Main

end
