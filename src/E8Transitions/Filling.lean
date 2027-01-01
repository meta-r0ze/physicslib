import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Which waves are taken?

Two carriers are never in one wave (`E8Action.CarrierStatistics.exclusion`). So a state is a set of waves that are taken. This module needs no more of the step than the phases of its waves.

* `least_filling`: of all sets the one with exactly the lower waves has the least total phase. `only_filling`: if no wave has the phase zero it is the only one. From it no event goes lower. It is the one that the weights of a tick leave (`VacuumLeft.vacuum_left`).
* `neutral`: the waves come in opposite pairs, so this set is one half of all waves. Empty and full count as opposite charges (`VacuumLeft.half`), so **the state of least phase has no charge**, as a closed lattice needs (`E8Action.ResponseLaw.response_source_neutral`).
* `vacancy`, `vacancy_wave`: **the place that a carrier leaves turns as a record too**, with the conjugate step. A missing lower wave has the phase of an upper one.
* `undone_tail`: if the chance to be undone at each tick falls as one over a volume, the sum of all later chances goes to zero. For a pair on open E8 this is proved in the pulse itself (`OutForGood.pair_leaves`).
-/

noncomputable section
namespace E8Transitions.Filling
open Finset Filter Topology Matrix

/-! ## The state of least phase -/

section filling
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)

/-- The lower waves. -/
def lower : Finset ι := univ.filter fun i => e i < 0

omit [Fintype ι] in
theorem cut (S T : Finset ι) : ∑ i ∈ S, e i = ∑ i ∈ S \ T, e i + ∑ i ∈ S ∩ T, e i := by
  rw [← sum_sdiff (inter_subset_left : S ∩ T ⊆ S), sdiff_inter_self_left]

theorem out_low {S : Finset ι} {i : ι} (h : i ∈ lower e \ S) : e i < 0 := (mem_filter.1 (Finset.mem_sdiff.1 h).1).2

theorem out_up {S : Finset ι} {i : ι} (h : i ∈ S \ lower e) : 0 ≤ e i :=
  not_lt.1 fun k => (Finset.mem_sdiff.1 h).2 (mem_filter.2 ⟨mem_univ i, k⟩)

/-- **To take the lower waves is least.** -/
theorem least_filling (S : Finset ι) : ∑ i ∈ lower e, e i ≤ ∑ i ∈ S, e i := by
  rw [cut e (lower e) S, cut e S (lower e), inter_comm S]
  have a : ∑ i ∈ lower e \ S, e i ≤ 0 := sum_nonpos fun i hi => (out_low e hi).le
  have b : 0 ≤ ∑ i ∈ S \ lower e, e i := sum_nonneg fun i hi => out_up e hi
  linarith

/-- **And it is the only one**, if no wave has the phase zero. -/
theorem only_filling (ne : ∀ i, e i ≠ 0) {S : Finset ι} (h : ∑ i ∈ S, e i = ∑ i ∈ lower e, e i) : S = lower e := by
  rw [cut e (lower e) S, cut e S (lower e), inter_comm S] at h
  have a (i) (hi : i ∈ lower e \ S) : e i < 0 := out_low e hi
  have b (i) (hi : i ∈ S \ lower e) : 0 < e i := lt_of_le_of_ne (out_up e hi) (ne i).symm
  have a' : ∑ i ∈ lower e \ S, e i ≤ 0 := sum_nonpos fun i hi => (a i hi).le
  have b' : 0 ≤ ∑ i ∈ S \ lower e, e i := sum_nonneg fun i hi => (b i hi).le
  refine Subset.antisymm (sdiff_eq_empty_iff_subset.1 ?_) (sdiff_eq_empty_iff_subset.1 ?_)
  · by_contra c
    have := sum_pos b (nonempty_iff_ne_empty.2 c)
    linarith
  · by_contra c
    have := sum_neg a (nonempty_iff_ne_empty.2 c)
    linarith

/-- **It is half of all waves**, so it has no charge if empty and full are opposite. -/
theorem neutral (ne : ∀ i, e i ≠ 0) (opposite : ι ≃ ι) (h : ∀ i, e (opposite i) = -e i) : 2 * (lower e).card = Fintype.card ι := by
  have c : (lower e).card = (lower e)ᶜ.card := by
    refine card_equiv opposite fun i => ?_
    have := ne i
    simp only [lower, mem_filter, mem_univ, true_and, mem_compl, h, not_lt]
    constructor <;> intro k
    · linarith
    · exact lt_of_le_of_ne (by linarith) this
  have := card_add_card_compl (lower e)
  omega
end filling

/-! ## The empty place -/

section
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **All waves but one are taken.** The amplitudes of `n − 1` carriers in `n` waves are the minors, and these are the entries of `(adjugate U)ᵀ`. Up to the phase `det U` of the full state they change by the conjugate step. -/
theorem vacancy {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) : (adjugate U)ᵀ = U.det • U.map star := by
  have a : adjugate U * U = U.det • 1 := adjugate_mul U
  have b : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have : adjugate U = U.det • Uᴴ := by
    calc adjugate U = adjugate U * (U * Uᴴ) := by rw [b, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, a, smul_mul, Matrix.one_mul]
  rw [this, transpose_smul]; rfl

omit [DecidableEq m] in
/-- **A missing wave with the phase `−ω` is a wave with the phase `+ω`.** -/
theorem vacancy_wave {U : Matrix m m ℂ} {v : m → ℂ} {ω : ℝ} (h : U *ᵥ v = Complex.exp (Complex.I * ω) • v) : U.map star *ᵥ star v = Complex.exp (-(Complex.I * ω)) • star v := by
  funext i
  have := congrArg star (congrFun h i)
  simp only [mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply, smul_eq_mul] at this
  simp only [mulVec, dotProduct, map_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, this]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]; simp
end

/-- **The chance to be undone fades.** -/
theorem undone_tail {p : ℕ → ℝ} {C : ℝ} (pos : ∀ n, 0 ≤ p n) (thin : ∀ n, p n ≤ C * (1 / (n : ℝ) ^ 3)) : Summable p ∧ Tendsto (fun N => ∑' n, p (n + N)) atTop (𝓝 0) :=
  ⟨.of_nonneg_of_le pos thin ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C), tendsto_sum_nat_add p⟩

end E8Transitions.Filling
