import PMAction.InclusiveRate
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The loop expansion on a finite substrate

On the finite substrate the photon-dressed Hamiltonian is `H = H₀ + g • V`, with `V` Hermitian and
`g` real. The resolvent is `G(z) = (z − H)⁻¹`. The loop expansion is the power series of `G` in `g`.

The `n`-th term is `g^n • R₀ (V R₀)^n`, where `R₀ = (z − H₀)⁻¹`. The forward amplitude is the
sandwich `⟨ψ, G ψ⟩`. Its `n`-th coefficient is `⟨ψ, R₀ (V R₀)^n ψ⟩ g^n`. The coupling `g` is
proportional to the charge, so `g²` is proportional to `α`: the `L`-loop correction (order `α^L`)
collects the terms `n = 2L` (two vertex insertions per photon).

The series converges on the finite substrate. The convergence radius depends on the lattice and on
`Im z`. This gives no continuum tail bound. The continuum values of the coefficients are defined
integrals (`PMElementaryParticlesDecay.DecayPremises`).

* `truncate` and `tail_bound`: scalar power-series truncation and its geometric tail bound.
* `neumann`: the resolvent as the Neumann series in `g`.
* `neumann_remainder`: the finite-order remainder of that series.
* `amplitudeCoeff` and `amplitude_series`: the forward amplitude as the same series.
* `amplitude_remainder`: the finite-order remainder of the forward amplitude.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Matrix.Norms.Operator

local instance {n : Type*} [Fintype n] : TopologicalSpace (Matrix n n ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace PMAction.LoopSeries

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite truncation of a real power series. -/
def truncate (c : ℕ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), c k * a ^ k

/-- **Orders four to six in one channel.** For `|a| ≤ a0 ≤ 1` and coefficients bounded by
`1000`, the sum of the fourth-, fifth- and sixth-order terms is at most `3000 a0⁴`. This is the
common three-term-tailed form used by the muon and tau radiative series. -/
theorem loopTail_bound {a a0 c4 c5 c6 : ℝ}
    (ha0 : 0 ≤ a0) (ha0le : a0 ≤ 1) (ha : |a| ≤ a0)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000) :
    (|c4 * a ^ 4 + c5 * a ^ 5 + c6 * a ^ 6| ≤ 1000 * (a0 ^ 4 + a0 ^ 5 + a0 ^ 6)) ∧
      |c4 * a ^ 4 + c5 * a ^ 5 + c6 * a ^ 6| ≤ 3000 * a0 ^ 4 := by
  have habs : 0 ≤ |a| := abs_nonneg a
  have h4pow : |a| ^ 4 ≤ a0 ^ 4 := pow_le_pow_left₀ habs ha 4
  have h5powA : |a| ^ 5 ≤ a0 ^ 5 := pow_le_pow_left₀ habs ha 5
  have h6powA : |a| ^ 6 ≤ a0 ^ 6 := pow_le_pow_left₀ habs ha 6
  have h4 : |c4 * a ^ 4| ≤ 1000 * a0 ^ 4 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hc4 h4pow (pow_nonneg habs 4) (by norm_num)
  have h5 : |c5 * a ^ 5| ≤ 1000 * a0 ^ 5 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hc5 h5powA (pow_nonneg habs 5) (by norm_num)
  have h6 : |c6 * a ^ 6| ≤ 1000 * a0 ^ 6 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hc6 h6powA (pow_nonneg habs 6) (by norm_num)
  have hfine : |c4 * a ^ 4 + c5 * a ^ 5 + c6 * a ^ 6| ≤
      1000 * (a0 ^ 4 + a0 ^ 5 + a0 ^ 6) := by
    calc
      |c4 * a ^ 4 + c5 * a ^ 5 + c6 * a ^ 6|
          ≤ |c4 * a ^ 4 + c5 * a ^ 5| + |c6 * a ^ 6| := abs_add_le _ _
      _ ≤ (|c4 * a ^ 4| + |c5 * a ^ 5|) + |c6 * a ^ 6| := by
        linarith [abs_add_le (c4 * a ^ 4) (c5 * a ^ 5)]
      _ ≤ 1000 * (a0 ^ 4 + a0 ^ 5 + a0 ^ 6) := by nlinarith [h4, h5, h6]
  have ha5 : a0 ^ 5 ≤ a0 ^ 4 := pow_le_pow_of_le_one ha0 ha0le (by norm_num : 4 ≤ 5)
  have ha6 : a0 ^ 6 ≤ a0 ^ 4 := pow_le_pow_of_le_one ha0 ha0le (by norm_num : 4 ≤ 6)
  constructor
  · exact hfine
  · calc
      |c4 * a ^ 4 + c5 * a ^ 5 + c6 * a ^ 6|
          ≤ 1000 * (a0 ^ 4 + a0 ^ 5 + a0 ^ 6) := hfine
      _ ≤ 3000 * a0 ^ 4 := by nlinarith [ha5, ha6]

/-- **Scalar tail bound.** If the coefficients grow at most geometrically, then the power series
converges and its tail after `N` is bounded by the geometric tail. -/
theorem tail_bound {c : ℕ → ℝ} {a B K : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (_hB : 0 ≤ B) (hK : 0 ≤ K) (hKa : K * a < 1)
    (h : ∀ k, N < k → |c k| ≤ B * K ^ k) :
    Summable (fun k : ℕ => c k * a ^ k) ∧
      |(∑' k : ℕ, c k * a ^ k) - truncate c a N| ≤
        B * (K * a) ^ (N + 1) / (1 - K * a) := by
  let f : ℕ → ℝ := fun k => c k * a ^ k
  let r : ℝ := K * a
  let m : ℕ := N + 1
  have hr0 : 0 ≤ r := mul_nonneg hK ha
  have hr1 : r < 1 := hKa
  have hgeom : Summable (fun k : ℕ => B * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  have hgeomShift : Summable (fun k : ℕ => B * r ^ (k + m)) := by
    simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hgeom.mul_left (r ^ m)
  have hterm : ∀ k : ℕ, ‖f (k + m)‖ ≤ B * r ^ (k + m) := by
    intro k
    have hnk : N < k + m := by omega
    have hc := h (k + m) hnk
    have hak : 0 ≤ a ^ (k + m) := pow_nonneg ha _
    calc
      ‖f (k + m)‖ = |c (k + m)| * a ^ (k + m) := by
        simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ha]
      _ ≤ (B * K ^ (k + m)) * a ^ (k + m) :=
        mul_le_mul_of_nonneg_right hc hak
      _ = B * r ^ (k + m) := by
        rw [show B * K ^ (k + m) * a ^ (k + m) = B * (K * a) ^ (k + m) by
          rw [mul_pow]
          ring]
  have htail : Summable (fun k : ℕ => f (k + m)) :=
    Summable.of_norm_bounded hgeomShift hterm
  have hsum : Summable f := (summable_nat_add_iff m).mp htail
  have hsplit := hsum.sum_add_tsum_nat_add m
  have hdiff : (∑' k : ℕ, f k) - truncate c a N = ∑' k : ℕ, f (k + m) := by
    rw [truncate, ← hsplit]
    abel
  constructor
  · exact hsum
  · calc
      |(∑' k : ℕ, c k * a ^ k) - truncate c a N| = |∑' k : ℕ, f (k + m)| := by
        rw [show (∑' k : ℕ, c k * a ^ k) = ∑' k : ℕ, f k from rfl, hdiff]
      _ = ‖∑' k : ℕ, f (k + m)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, ‖f (k + m)‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' k : ℕ, B * r ^ (k + m) := htail.norm.tsum_le_tsum hterm hgeomShift
      _ = B * r ^ m / (1 - r) := by
        rw [show (fun k : ℕ => B * r ^ (k + m)) = fun k : ℕ => (B * r ^ m) * r ^ k by
          funext k; rw [pow_add]; ring]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        ring
      _ = B * (K * a) ^ (N + 1) / (1 - K * a) := by rfl

/-- The `n`-th Neumann term `R₀ (V R₀)^n`. -/
def loopTerm (R0 V : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  R0 * (V * R0) ^ k

variable {H0 V R0 : Matrix n n ℂ} {z : ℂ} {g : ℝ}

/-- The operator norm of the matrix identity is at most one, also on an empty index type. -/
private lemma norm_one_matrix_le_one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  simp

/-- The operator norm is submultiplicative for every power, including power zero. -/
private lemma norm_pow_le_all (t : Matrix n n ℂ) (k : ℕ) : ‖t ^ k‖ ≤ ‖t‖ ^ k := by
  cases k with
  | zero => simpa using norm_one_matrix_le_one (n := n)
  | succ k => exact norm_pow_le' t (Nat.succ_pos k)

/-- `z − H₀ − gV = (1 − R₀ gV)(z − H₀)` when `R₀ = (z − H₀)⁻¹`. -/
private lemma resolvent_factor
    (hR0 : R0 = (z • (1 : Matrix n n ℂ) - H0)⁻¹)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H0).det) :
    z • (1 : Matrix n n ℂ) - (H0 + g • V) =
      (1 - g • (V * R0)) * (z • (1 : Matrix n n ℂ) - H0) := by
  have hRA : R0 * (z • (1 : Matrix n n ℂ) - H0) = 1 := by
    rw [hR0]
    exact nonsing_inv_mul _ hA
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hRA, Matrix.mul_one]
  abel

/-- **The Neumann series of the resolvent.** The resolvent of `H₀ + gV` is the geometric series of
`R₀ gV`, equivalently the series of `g^n • R₀ (V R₀)^n`. -/
theorem neumann
    (hR0 : R0 = (z • (1 : Matrix n n ℂ) - H0)⁻¹)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H0).det)
    (hq : ‖g • V‖ * ‖R0‖ < 1) :
    (z • (1 : Matrix n n ℂ) - (H0 + g • V))⁻¹ =
        ∑' k : ℕ, (g ^ k : ℝ) • loopTerm R0 V k ∧
      Summable (fun k : ℕ => (g ^ k : ℝ) • loopTerm R0 V k) := by
  let A : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - H0
  let t : Matrix n n ℂ := g • (V * R0)
  have htq : ‖t‖ ≤ |g| * ‖V‖ * ‖R0‖ := by
    calc
      ‖t‖ = |g| * ‖V * R0‖ := by
        simp only [t, norm_smul, Real.norm_eq_abs]
      _ ≤ |g| * (‖V‖ * ‖R0‖) := by
        gcongr
        exact norm_mul_le V R0
      _ = |g| * ‖V‖ * ‖R0‖ := by ring
  have hq' : ‖t‖ < 1 := by
    exact lt_of_le_of_lt htq (by rw [show |g| * ‖V‖ * ‖R0‖ = ‖g • V‖ * ‖R0‖ by
      rw [norm_smul, Real.norm_eq_abs]]; exact hq)
  have htunit : IsUnit (1 - t) := isUnit_one_sub_of_norm_lt_one hq'
  have hsumT : Summable (fun k : ℕ => t ^ k) :=
    summable_geometric_of_norm_lt_one hq'
  have hterm : ∀ k : ℕ, R0 * t ^ k = (g ^ k : ℝ) • loopTerm R0 V k := by
    intro k
    rw [show t ^ k = (g ^ k : ℝ) • (V * R0) ^ k by
      simp only [t, smul_pow]]
    rw [loopTerm, Matrix.mul_smul]
  have hsum : Summable (fun k : ℕ => (g ^ k : ℝ) • loopTerm R0 V k) := by
    simpa only [hterm] using hsumT.mul_left R0
  have hB : z • (1 : Matrix n n ℂ) - (H0 + g • V) = (1 - t) * A := by
    simpa only [A, t] using resolvent_factor (H0 := H0) (V := V) (g := g) (R0 := R0) hR0 hA
  have hinv : Ring.inverse A = R0 := by
    rw [hR0, Matrix.nonsing_inv_eq_ringInverse]
  have hgeom : Ring.inverse (1 - t) = ∑' k : ℕ, t ^ k :=
    (geom_series_eq_inverse t hq').symm
  constructor
  · calc
      (z • (1 : Matrix n n ℂ) - (H0 + g • V))⁻¹ =
          Ring.inverse ((1 - t) * A) := by
        rw [hB, Matrix.nonsing_inv_eq_ringInverse]
      _ = Ring.inverse A * Ring.inverse (1 - t) := by
        rw [Ring.inverse_mul (Or.inl htunit)]
      _ = R0 * (∑' k : ℕ, t ^ k) := by rw [hinv, hgeom]
      _ = ∑' k : ℕ, R0 * t ^ k := by rw [hsumT.tsum_mul_left]
      _ = ∑' k : ℕ, (g ^ k : ℝ) • loopTerm R0 V k := by
        apply tsum_congr
        intro k
        exact hterm k
  · exact hsum

/-- **Remainder of the Neumann series.** The tail after `N` is bounded by the geometric remainder
with `q = |g| ‖V‖ ‖R₀‖`. -/
theorem neumann_remainder
    (hR0 : R0 = (z • (1 : Matrix n n ℂ) - H0)⁻¹)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H0).det)
    (hq : ‖g • V‖ * ‖R0‖ < 1) (N : ℕ) :
    ‖resolvent (H0 + g • V) z -
        ∑ k ∈ Finset.range (N + 1), (g ^ k : ℝ) • loopTerm R0 V k‖ ≤
      ‖R0‖ * (|g| * ‖V‖ * ‖R0‖) ^ (N + 1) /
        (1 - |g| * ‖V‖ * ‖R0‖) := by
  let A : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - H0
  let t : Matrix n n ℂ := g • (V * R0)
  let q : ℝ := |g| * ‖V‖ * ‖R0‖
  have htq : ‖t‖ ≤ q := by
    calc
      ‖t‖ = |g| * ‖V * R0‖ := by
        simp only [t, norm_smul, Real.norm_eq_abs]
      _ ≤ |g| * (‖V‖ * ‖R0‖) := by
        gcongr
        exact norm_mul_le V R0
      _ = q := by simp only [q, mul_assoc]
  have hqEq : ‖g • V‖ * ‖R0‖ = q := by
    simp only [q, norm_smul, Real.norm_eq_abs]
  have hq1 : q < 1 := by rw [← hqEq]; exact hq
  have hq0 : 0 ≤ q := by positivity
  have hq' : ‖t‖ < 1 := lt_of_le_of_lt htq hq1
  have htunit : IsUnit (1 - t) := isUnit_one_sub_of_norm_lt_one hq'
  have hsumT : Summable (fun k : ℕ => t ^ k) :=
    summable_geometric_of_norm_lt_one hq'
  have hterm : ∀ k : ℕ, R0 * t ^ k = (g ^ k : ℝ) • loopTerm R0 V k := by
    intro k
    rw [show t ^ k = (g ^ k : ℝ) • (V * R0) ^ k by
      simp only [t, smul_pow]]
    rw [loopTerm, Matrix.mul_smul]
  have hpartial : R0 * (∑ k ∈ Finset.range (N + 1), t ^ k) =
      ∑ k ∈ Finset.range (N + 1), (g ^ k : ℝ) • loopTerm R0 V k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hterm k
  have hB : z • (1 : Matrix n n ℂ) - (H0 + g • V) = (1 - t) * A := by
    simpa only [A, t] using resolvent_factor (H0 := H0) (V := V) (g := g) (R0 := R0) hR0 hA
  have hinv : Ring.inverse A = R0 := by
    rw [hR0, Matrix.nonsing_inv_eq_ringInverse]
  have hres : resolvent (H0 + g • V) z = R0 * Ring.inverse (1 - t) := by
    unfold resolvent
    rw [Algebra.algebraMap_eq_smul_one, hB, Ring.inverse_mul (Or.inl htunit), hinv]
  have hrec := NormedRing.inverse_one_sub_nth_order' (R := Matrix n n ℂ) (N + 1) hq'
  have hres' : resolvent (H0 + g • V) z =
      R0 * (∑ k ∈ Finset.range (N + 1), t ^ k + t ^ (N + 1) * Ring.inverse (1 - t)) := by
    rw [hres]
    conv_lhs => rw [hrec]
  have hdiff : resolvent (H0 + g • V) z -
      ∑ k ∈ Finset.range (N + 1), (g ^ k : ℝ) • loopTerm R0 V k =
        R0 * (t ^ (N + 1) * Ring.inverse (1 - t)) := by
    rw [hres', Matrix.mul_add, hpartial]
    abel
  have hinvBound : ‖Ring.inverse (1 - t)‖ ≤ (1 - ‖t‖)⁻¹ := by
    have hgeom : Ring.inverse (1 - t) = ∑' k : ℕ, t ^ k :=
      (geom_series_eq_inverse t hq').symm
    rw [hgeom]
    calc
      ‖∑' k : ℕ, t ^ k‖ ≤ ∑' k : ℕ, ‖t ^ k‖ := norm_tsum_le_tsum_norm hsumT.norm
      _ ≤ ∑' k : ℕ, ‖t‖ ^ k :=
        hsumT.norm.tsum_le_tsum (fun k => norm_pow_le_all t k)
          (summable_geometric_of_lt_one (norm_nonneg t) hq')
      _ = (1 - ‖t‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg t) hq'
  calc
    ‖resolvent (H0 + g • V) z -
        ∑ k ∈ Finset.range (N + 1), (g ^ k : ℝ) • loopTerm R0 V k‖
        = ‖R0 * (t ^ (N + 1) * Ring.inverse (1 - t))‖ := by rw [hdiff]
    _ ≤ ‖R0‖ * (‖t ^ (N + 1)‖ * ‖Ring.inverse (1 - t)‖) := by
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact norm_mul_le _ _
    _ ≤ ‖R0‖ * (‖t‖ ^ (N + 1) * (1 - ‖t‖)⁻¹) := by
      have h1 : ‖t ^ (N + 1)‖ ≤ ‖t‖ ^ (N + 1) := norm_pow_le_all t (N + 1)
      have hprod : ‖t ^ (N + 1)‖ * ‖Ring.inverse (1 - t)‖ ≤
          ‖t‖ ^ (N + 1) * (1 - ‖t‖)⁻¹ :=
        mul_le_mul h1 hinvBound (norm_nonneg _) (pow_nonneg (norm_nonneg t) _)
      exact mul_le_mul_of_nonneg_left hprod (norm_nonneg R0)
    _ ≤ ‖R0‖ * (q ^ (N + 1) * (1 - q)⁻¹) := by
      have hp : ‖t‖ ^ (N + 1) ≤ q ^ (N + 1) :=
        pow_le_pow_left₀ (norm_nonneg t) htq (N + 1)
      have hi : (1 - ‖t‖)⁻¹ ≤ (1 - q)⁻¹ :=
        (inv_le_inv₀ (by linarith : 0 < 1 - ‖t‖) (by linarith : 0 < 1 - q)).mpr
          (by linarith : 1 - q ≤ 1 - ‖t‖)
      have hprod : ‖t‖ ^ (N + 1) * (1 - ‖t‖)⁻¹ ≤
          q ^ (N + 1) * (1 - q)⁻¹ :=
        mul_le_mul hp hi (inv_nonneg.mpr (by linarith)) (pow_nonneg hq0 _)
      exact mul_le_mul_of_nonneg_left hprod (norm_nonneg R0)
    _ = ‖R0‖ * q ^ (N + 1) / (1 - q) := by
      rw [div_eq_mul_inv]
      ring
    _ = ‖R0‖ * (|g| * ‖V‖ * ‖R0‖) ^ (N + 1) /
        (1 - |g| * ‖V‖ * ‖R0‖) := by simp only [q]

/-- The `n`-th forward-amplitude coefficient `⟨ψ, R₀ (V R₀)^n ψ⟩`. -/
def amplitudeCoeff (ψ : n → ℂ) (R0 V : Matrix n n ℂ) (k : ℕ) : ℂ :=
  star ψ ⬝ᵥ (loopTerm R0 V k *ᵥ ψ)

/-- **The forward amplitude as a loop series.** The `n`-th term is `g^n` times the `n`-th
coefficient `⟨ψ, R₀ (V R₀)^n ψ⟩`. -/
theorem amplitude_series
    (ψ : n → ℂ)
    (hR0 : R0 = (z • (1 : Matrix n n ℂ) - H0)⁻¹)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H0).det)
    (hq : ‖g • V‖ * ‖R0‖ < 1) :
    star ψ ⬝ᵥ (resolvent (H0 + g • V) z *ᵥ ψ) =
      ∑' k : ℕ, (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k := by
  obtain ⟨hEq, hsum⟩ := neumann (H0 := H0) (V := V) (R0 := R0) (z := z) (g := g) hR0 hA hq
  let φ : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => star ψ ⬝ᵥ (A *ᵥ ψ)
      map_add' := by
        intro A B
        rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by
        intro c A
        simp only [Matrix.smul_mulVec, dotProduct_smul]
        rfl }
  let φc : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap φ
  have hmap := φc.map_tsum hsum
  have hterm : ∀ k : ℕ, φ ((g ^ k : ℝ) • loopTerm R0 V k) =
      (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k := by
    intro k
    change star ψ ⬝ᵥ (((g ^ k : ℝ) • loopTerm R0 V k) *ᵥ ψ) =
      (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k
    rw [Matrix.smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul, amplitudeCoeff]
    norm_cast
  calc
    star ψ ⬝ᵥ (resolvent (H0 + g • V) z *ᵥ ψ) =
        φ ((z • (1 : Matrix n n ℂ) - (H0 + g • V))⁻¹) := by
      rw [show φ ((z • (1 : Matrix n n ℂ) - (H0 + g • V))⁻¹) =
        star ψ ⬝ᵥ (((z • (1 : Matrix n n ℂ) - (H0 + g • V))⁻¹) *ᵥ ψ) from rfl]
      simp only [resolvent, Algebra.algebraMap_eq_smul_one]
      rw [Matrix.nonsing_inv_eq_ringInverse]
    _ = φ (∑' k : ℕ, (g ^ k : ℝ) • loopTerm R0 V k) := by rw [hEq]
    _ = ∑' k : ℕ, φ ((g ^ k : ℝ) • loopTerm R0 V k) := hmap
    _ = ∑' k : ℕ, (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k := by
      apply tsum_congr
      intro k
      exact hterm k

/-- **Remainder of the forward amplitude.** The state enters through its `ℓ¹` norm. -/
theorem amplitude_remainder
    (ψ : n → ℂ)
    (hR0 : R0 = (z • (1 : Matrix n n ℂ) - H0)⁻¹)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H0).det)
    (hq : ‖g • V‖ * ‖R0‖ < 1) (N : ℕ) :
    ‖star ψ ⬝ᵥ (resolvent (H0 + g • V) z *ᵥ ψ) -
        ∑ k ∈ Finset.range (N + 1), (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k‖ ≤
      (∑ i, ‖ψ i‖) ^ 2 *
        (‖R0‖ * (|g| * ‖V‖ * ‖R0‖) ^ (N + 1) /
          (1 - |g| * ‖V‖ * ‖R0‖)) := by
  let E : Matrix n n ℂ := resolvent (H0 + g • V) z -
    ∑ k ∈ Finset.range (N + 1), (g ^ k : ℝ) • loopTerm R0 V k
  have hmat := neumann_remainder (H0 := H0) (V := V) (R0 := R0) (z := z) (g := g)
    hR0 hA hq N
  have hpartialDot : (∑ k ∈ Finset.range (N + 1), (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k) =
      star ψ ⬝ᵥ ((∑ k ∈ Finset.range (N + 1),
        (g ^ k : ℝ) • loopTerm R0 V k) *ᵥ ψ) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [amplitudeCoeff, Matrix.smul_mulVec, dotProduct_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    norm_cast
  have hdiff : star ψ ⬝ᵥ (resolvent (H0 + g • V) z *ᵥ ψ) -
      ∑ k ∈ Finset.range (N + 1), (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k =
        star ψ ⬝ᵥ (E *ᵥ ψ) := by
    rw [hpartialDot, ← dotProduct_sub]
    congr 1
    rw [Matrix.sub_mulVec]
  have hdot : ‖star ψ ⬝ᵥ (E *ᵥ ψ)‖ ≤ (∑ i, ‖ψ i‖) * ‖E *ᵥ ψ‖ := by
    calc
      ‖star ψ ⬝ᵥ (E *ᵥ ψ)‖ = ‖∑ i, star (ψ i) * (E *ᵥ ψ) i‖ := by
        simp only [dotProduct, Pi.star_apply]
      _ ≤ ∑ i, ‖star (ψ i) * (E *ᵥ ψ) i‖ := norm_sum_le _ _
      _ = ∑ i, ‖ψ i‖ * ‖(E *ᵥ ψ) i‖ := by simp only [norm_mul, norm_star]
      _ ≤ ∑ i, ‖ψ i‖ * ‖E *ᵥ ψ‖ := by
        gcongr with i
        exact norm_le_pi_norm (E *ᵥ ψ) i
      _ = (∑ i, ‖ψ i‖) * ‖E *ᵥ ψ‖ := by rw [Finset.sum_mul]
  have hsup : ‖ψ‖ ≤ ∑ i, ‖ψ i‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).mpr ?_
    intro i
    exact Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hvec : ‖E *ᵥ ψ‖ ≤ ‖E‖ * (∑ i, ‖ψ i‖) := by
    calc
      ‖E *ᵥ ψ‖ ≤ ‖E‖ * ‖ψ‖ := Matrix.linfty_opNorm_mulVec E ψ
      _ ≤ ‖E‖ * (∑ i, ‖ψ i‖) :=
        mul_le_mul_of_nonneg_left hsup (norm_nonneg E)
  calc
    ‖star ψ ⬝ᵥ (resolvent (H0 + g • V) z *ᵥ ψ) -
        ∑ k ∈ Finset.range (N + 1), (g ^ k : ℂ) * amplitudeCoeff ψ R0 V k‖
        = ‖star ψ ⬝ᵥ (E *ᵥ ψ)‖ := by rw [hdiff]
    _ ≤ (∑ i, ‖ψ i‖) * ‖E *ᵥ ψ‖ := hdot
    _ ≤ (∑ i, ‖ψ i‖) * (‖E‖ * (∑ i, ‖ψ i‖)) := by
      exact mul_le_mul_of_nonneg_left hvec (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ ≤ (∑ i, ‖ψ i‖) * ((‖R0‖ * (|g| * ‖V‖ * ‖R0‖) ^ (N + 1) /
          (1 - |g| * ‖V‖ * ‖R0‖)) * (∑ i, ‖ψ i‖)) := by
      have hs : 0 ≤ ∑ i, ‖ψ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmat hs) hs
    _ = (∑ i, ‖ψ i‖) ^ 2 *
        (‖R0‖ * (|g| * ‖V‖ * ‖R0‖) ^ (N + 1) /
          (1 - |g| * ‖V‖ * ‖R0‖)) := by ring

end PMAction.LoopSeries
