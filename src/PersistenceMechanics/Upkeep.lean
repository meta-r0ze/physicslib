import PersistenceMechanics.Execution.AdmittedExecution
import PersistenceMechanics.StationaryNecessity

/-!
# What pays for upkeep, and can it be saved?

A held record has an intake and a demand per tick, and a reserve that adds up the difference (`PillarNecessity.Model`, `StationaryNecessity.Model`).

**The threshold.** `regimes`: with more demand than intake the reserve lasts as long as the start allows and no longer. With equal ones it stays. With less demand it grows. So the condition to last is `demand ≤ intake`, and nothing else.

**A reserve that grows is not a state of a finite record.**
* `no_store`: a reading that gains the same amount at each tick gains nothing, if the state comes back.
* `finite_saturated`: **an admitted execution on finitely many states has intake equal to demand.** So with less demand than intake its states have to be without end. In the records of this library it is the count of ticks that has no end, and the reserve is read from it.
* `full_store_loses`: a store with a top that is full takes two states to one. So an update that loses nothing has to put the rest somewhere else.

**Service or stock?** `closed_bill`: in a closed collection that only passes its stock around, no bill that uses it up can be paid for good. So upkeep that lasts in a closed world is a use of capacity that is there again at each tick. It is no fuel.

`crowd`: if each record takes at least `b` of one common capacity `C`, there are at most `C / b` of them. This needs a common capacity and a least bill. The source of both is owed by the application.

No substrate is assumed here.
-/

namespace PersistenceMechanics.Upkeep
open PillarNecessity Execution Function

/-- **A reading that gains the same amount at each tick gains nothing**, if the state comes back. -/
theorem no_store {S : Type*} {step : S → S} {store : S → ℝ} {g : ℝ} (gain : ∀ s, store (step s) = store s + g) {s : S} {n : ℕ} (hn : 0 < n) (back : step^[n] s = s) : g = 0 := by
  have h : ∀ k : ℕ, store (step^[k] s) = store s + k * g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', gain, ih]; push_cast; ring
  have := h n
  rw [back] at this
  have z : (n : ℝ) * g = 0 := by linarith
  exact (mul_eq_zero.1 z).resolve_left (by exact_mod_cast hn.ne')

section admitted
variable {E P : Type*} [NormedAddCommGroup E]

theorem reserve_at (m : Model E P) (t : ℕ) : (m.trace t).reserve = (m.trace 0).reserve + t * (m.intake - m.demand) := by
  induction t with
  | zero => simp
  | succ t ih => rw [m.reserve_step, ih]; push_cast; ring

/-- **On finitely many states intake and demand are equal.** The reserve is a reading of the state, and the states run out. -/
theorem finite_saturated (x : AdmittedExecution E P) [Finite x.Sub] : x.model.intake = x.model.demand := by
  obtain ⟨m, n, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun t : ℕ => x.tick^[t] x.start
  have a := reserve_at x.model m
  have b := reserve_at x.model n
  rw [x.reads_trace] at a b
  rw [e] at a
  have z : ((m : ℝ) - n) * (x.model.intake - x.model.demand) = 0 := by linarith
  rcases mul_eq_zero.1 z with h | h
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h) ne
  · linarith
end admitted

/-- **The three cases.** -/
theorem regimes (m : StationaryNecessity.Model) :
    (∀ t : ℕ, 0 ≤ m.reserve t ↔ t * (m.demand - m.intake) ≤ m.reserve 0) ∧
    (m.demand = m.intake → ∀ t, m.reserve t = m.reserve 0) ∧
    (m.demand < m.intake → StrictMono m.reserve) := by
  have h : ∀ t : ℕ, m.reserve t = m.reserve 0 + t * (m.intake - m.demand) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [m.reserve_step, ih]; push_cast; ring
  refine ⟨fun t => ?_, fun e t => ?_, fun lt => strictMono_nat_of_lt_succ fun t => ?_⟩
  · rw [h t]; constructor <;> intro k <;> linarith
  · rw [h t, e]; ring
  · rw [m.reserve_step]; linarith

/-- **A full store loses.** With the top `C` and the gain `g` a store that is full and one that is not yet full have the same next state. -/
theorem full_store_loses {C g : ℝ} (hg : 0 < g) : ¬Injective fun r : ℝ => min C (r + g) := fun h => by
  have := @h C (C - g) (by simp [hg.le])
  linarith

/-- **In a closed collection no bill that is used up can be paid for good.** `pass t i j` is what `i` gives to `j` in the tick `t`. -/
theorem closed_bill {ι : Type*} [Fintype ι] {r : ℕ → ι → ℝ} {bill : ι → ℝ} {pass : ℕ → ι → ι → ℝ}
    (step : ∀ t i, r (t + 1) i = r t i - bill i + ∑ j, pass t j i - ∑ j, pass t i j) (held : ∀ t i, 0 ≤ r t i) : ∑ i, bill i ≤ 0 := by
  have total : ∀ t : ℕ, ∑ i, r t i = ∑ i, r 0 i - t * ∑ i, bill i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      simp_rw [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => pass t j i), ih]
      push_cast; ring
  by_contra no
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, r 0 i) / ∑ i, bill i)
  rw [div_lt_iff₀ (not_le.1 no)] at hn
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => held n i
  rw [total] at this
  linarith

/-- **A common capacity and a least bill limit the number.** -/
theorem crowd {ι : Type*} [Fintype ι] {bill : ι → ℝ} {b C : ℝ} (least : ∀ i, b ≤ bill i) (fits : ∑ i, bill i ≤ C) : Fintype.card ι * b ≤ C := by
  refine le_trans ?_ fits
  simpa using Finset.card_nsmul_le_sum Finset.univ bill b fun i _ => least i

end PersistenceMechanics.Upkeep
