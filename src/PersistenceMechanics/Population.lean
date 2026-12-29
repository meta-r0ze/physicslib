import PersistenceMechanics.Execution.InducedWhole
import PersistenceMechanics.ReversibleEncoding

/-!
# How many records does a closed world hold?

A record of a closed world is a reading of its state. It follows its own rule if the next value depends on the present one only (`ReversibleEncoding.Lumpable`). Several are **separate** if each choice of values for them is there (`Separate`).

* `side_by_side`: the parts of a composite execution are separate and follow their own rules. So this is what the parts of `Execution.CompositeExecution` are.
* `room`: `n` separate records with two values or more need `2ⁿ` states.
* `same_number`: **for an update that loses nothing time does not change their number.** What is separate later was separate before, read through the update.
* `shared`: two records that both hold one part that changes are not separate. **So two records with one common reference are parts of one record, unless the reference is a value that never differs** (`shared_fixed`). Two executions that each get a copy of the same service are separate, since each has its own copy in its state.
* `fusion`: if two become one with fewer values and nothing is lost, a rest has to hold what is missing. The way back is a division, and it uses up this rest.

**What this does not count.** These are readings with definite values. The parts of an entangled state can each be held and are not separate in this sense (`JointParts.not_separate`). So this is a limit on information and not on the number of held parts.

So a closed world does not make a record out of nothing and does not lose one. What can change is where its records are and which of them are read.

No substrate is assumed here.
-/

namespace PersistenceMechanics.Population
open Function ReversibleEncoding Execution Execution.CompositeExecution PillarNecessity

variable {S : Type*} {ι : Type*} {R : ι → Type*}

/-- The readings do not limit each other: each choice of one value for each of them is there. -/
def Separate (r : ∀ i, S → R i) : Prop := Surjective fun s i => r i s

/-- **Room.** `n` separate records, each with two values or more, need `2ⁿ` states. -/
theorem room [Fintype S] [Fintype ι] [∀ i, Nontrivial (R i)] {r : ∀ i, S → R i} (h : Separate r) : 2 ^ Fintype.card ι ≤ Fintype.card S := by
  classical
  choose a b ne using fun i => exists_pair_ne (R i)
  choose s hs using fun f : ι → Bool => h fun i => if f i then a i else b i
  have inj : Injective s := fun f g e => by
    funext i
    have x := congrFun (hs f) i
    have y := congrFun (hs g) i
    simp only [e] at x
    have z := x.symm.trans y
    cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at z ⊢
    · exact ne i z.symm
    · exact ne i z
  simpa using Fintype.card_le_of_injective s inj

/-- **Time does not change the number.** For an update that reaches each state, readings are separate now exactly if they are separate when they are taken `n` ticks later. And what follows its own rule now does so later. -/
theorem same_number {step : S → S} (onto : Surjective step) (r : ∀ i, S → R i) (n : ℕ) :
    (Separate r ↔ Separate fun i s => r i (step^[n] s)) ∧ ∀ i, Lumpable step (r i) → Lumpable step fun s => r i (step^[n] s) := by
  refine ⟨⟨fun h => h.comp (onto.iterate n), fun h f => ?_⟩, fun i h x y e => ?_⟩
  · obtain ⟨s, hs⟩ := h f; exact ⟨step^[n] s, hs⟩
  · have := h _ _ e
    dsimp only at this ⊢
    rwa [← iterate_succ_apply' step, ← iterate_succ_apply' step, iterate_succ_apply, iterate_succ_apply] at this

/-- **A part that two records share keeps them from being separate**, if it has more than one value. -/
theorem shared {r : ∀ i, S → R i} {i j : ι} (ij : i ≠ j) {Q : Type*} (q : S → Q) (f : R i → Q) (g : R j → Q) (hf : ∀ s, f (r i s) = q s) (hg : ∀ s, g (r j s) = q s) {s t : S} (two : q s ≠ q t) : ¬Separate r := by
  classical
  intro h
  obtain ⟨u, hu⟩ := h (update (fun k => r k s) j (r j t))
  have a : r i u = r i s := by have := congrFun hu i; rwa [update_of_ne ij] at this
  have b : r j u = r j t := by have := congrFun hu j; rwa [update_self] at this
  exact two (by rw [← hf s, ← a, hf, ← hg, b, hg])

/-- **A shared part with one value does no harm**: two bits and a common part that never differs. -/
theorem shared_fixed : Separate (S := Bool × Bool) (R := fun _ : Fin 2 => Bool × Unit) ![fun s => (s.1, ()), fun s => (s.2, ())] := fun f =>
  ⟨((f 0).1, (f 1).1), by funext i; fin_cases i <;> rfl⟩

section parts
variable {E P : Type*} [NormedAddCommGroup E] [ProtocolReading P] {n : ℕ} (part : Fin n → AdmittedExecution E P)

omit [ProtocolReading P] in
/-- **Executions side by side are separate, and each follows its own rule.** -/
theorem side_by_side : Separate (fun i (s : JointState part) => s i) ∧ ∀ i, Lumpable (jointTick part) fun s => s i :=
  ⟨fun f => ⟨f, rfl⟩, fun i x y e => joint_tick_local part x y i e⟩
end parts

/-- **Fusion.** If two records with `A` and `B` values become one with `Q` values and nothing is lost, the rest has to hold what is missing. The way back is the division, and it needs the same rest. -/
theorem fusion {A B Q M : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype M] (f : A × B → Q × M) (h : Injective f) :
    Fintype.card A * Fintype.card B ≤ Fintype.card Q * Fintype.card M ∧ (Fintype.card Q < Fintype.card A * Fintype.card B → Nontrivial M) := by
  have k := Fintype.card_le_of_injective f h
  rw [Fintype.card_prod, Fintype.card_prod] at k
  refine ⟨k, fun lt => Fintype.one_lt_card_iff_nontrivial.1 ?_⟩
  by_contra no
  have : Fintype.card Q * Fintype.card M ≤ Fintype.card Q * 1 := Nat.mul_le_mul_left _ (not_lt.1 no)
  omega

end PersistenceMechanics.Population
