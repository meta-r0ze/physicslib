import PMKAutomaton.FixedWalk
import PMAction.NativeExternal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The charged-fermion line on the aligned roots

The decay's fermion line is the aligned-root Wilson Hamiltonian (`WilsonRoots.hamiltonian`) at the
fixed rates (`FixedWalk.fixedRates`). This module gives what the decay uses, from that line.

* `vector_root`, `scalar_root`: the root sums in closed form, for any rates. The kinetic vector is
  `−sin kⱼ (2(a₀+a₁) + (4a₂/√2) Σ_{l≠j} cos k_l)`; the scalar is
  `2(a₀+a₁) Σ cos kⱼ + 4a₂ Σ_{j<l} cos kⱼ cos k_l`.
* `vector_fixed`, `scalar_fixed`: at the fixed rates, `−(sin kⱼ/3)(1 + Σ_{l≠j} cos k_l)` and
  `(1/3) Σ cos kⱼ + (√2/3) Σ_{j<l} cos kⱼ cos k_l`.
* `root_wall_block`: one wall's block, `kinetic + (scalar − m0) β`, is the Dirac Hamiltonian
  `Hd` at momentum `vector` and mass `scalar − m0` (`NativeExternal.Hd`). So the external
  spinors are the block's eigenmodes (`NativeExternal.kernel_iff_eigen`) with these readings: the
  external states of the decay come from this line.
* `root_ward`: the vertex is the block's finite difference, and the propagator Ward identity
  holds exactly at every momentum (the resolvent identity).
* `fixed_no_doubler`: on the cube `|kⱼ| ≤ π` the light branch's square,
  `|vector|² + lightGap(scalar − W)²`, is at least `c |k|²`, `c = min(4/(9π²), lightGap(1/3)²/(3π²))`.
  Zero only at `k = 0`: no doublers anywhere in the zone, the lower-bound condition of Reisz's
  theorem. Near zero the kinetic vector carries it (`cos ≥ 0`); away from zero the Wilson
  detuning is at least `1/3`.
-/

noncomputable section
namespace PMKAutomaton.RootFermion
open Matrix PMAction ConcreteFermion PMKAutomaton.WilsonRoots

/-- **The kinetic vector in closed form.** -/
theorem vector_root (a k : Fin 3 → ℝ) (j : Fin 3) :
    vector a k j = -Real.sin (k j) * (2 * (a 0 + a 1) +
      4 * a 2 / Real.sqrt 2 * ((∑ l, Real.cos (k l)) - Real.cos (k j))) := by
  have hn := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  fin_cases j <;>
    norm_num [vector, rootData, datumPhase, datumLength, Fin.sum_univ_three, Real.sin_add,
      Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_neg, Real.cos_neg] <;>
    field_simp <;> ring

/-- **The scalar in closed form.** -/
theorem scalar_root (a k : Fin 3 → ℝ) :
    scalar a k = 2 * (a 0 + a 1) * ∑ j, Real.cos (k j) +
      4 * a 2 * (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  norm_num [scalar, rootData, datumPhase, Fin.sum_univ_three, Real.cos_add, Real.cos_sub,
    Real.sin_neg, Real.cos_neg]
  ring

lemma silent_coeff : 4 * (Real.sqrt 2 / 12) / Real.sqrt 2 = 1 / 3 := by
  have hn := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  rw [div_eq_iff hn]
  ring

theorem vector_fixed (k : Fin 3 → ℝ) (j : Fin 3) :
    vector FixedWalk.fixedRates k j =
      -(Real.sin (k j) / 3) * (1 + ((∑ l, Real.cos (k l)) - Real.cos (k j))) := by
  rw [vector_root]
  have h0 : FixedWalk.fixedRates 0 = 1 / 12 := rfl
  have h1 : FixedWalk.fixedRates 1 = 1 / 12 := rfl
  have h2 : FixedWalk.fixedRates 2 = Real.sqrt 2 / 12 := rfl
  rw [h0, h1, h2, silent_coeff]
  ring

theorem scalar_fixed (k : Fin 3 → ℝ) :
    scalar FixedWalk.fixedRates k = (1 / 3) * ∑ j, Real.cos (k j) +
      Real.sqrt 2 / 3 * (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  rw [scalar_root]
  have h0 : FixedWalk.fixedRates 0 = 1 / 12 := rfl
  have h1 : FixedWalk.fixedRates 1 = 1 / 12 := rfl
  have h2 : FixedWalk.fixedRates 2 = Real.sqrt 2 / 12 := rfl
  rw [h0, h1, h2]
  ring

/-- One wall's block of the root Hamiltonian. -/
def rootBlock (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) : Spin :=
  kinetic a k + (scalar a k - m0) • beta

/-- **The wall block is the Dirac Hamiltonian at the root readings.** -/
theorem root_wall_block (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (E : ℝ) :
    rootBlock a m0 k =
      NativeExternal.Hd ![E, vector a k 0, vector a k 1, vector a k 2] (scalar a k - m0) := by
  simp only [rootBlock, kinetic, PinAction.spatial, Fin.sum_univ_three, NativeExternal.Hd,
    Complex.coe_smul]
  rfl

/-- The block's propagator at complex energy `z`. -/
def rootProp (a : Fin 3 → ℝ) (m0 : ℝ) (z : ℂ) (k : Fin 3 → ℝ) : Spin :=
  (z • (1 : Spin) - rootBlock a m0 k)⁻¹

/-- **The Ward identity, exact at every momentum.** The vertex is the block's finite difference. -/
theorem root_ward (a : Fin 3 → ℝ) (m0 : ℝ) (z : ℂ) (k q : Fin 3 → ℝ)
    (hA : IsUnit (z • (1 : Spin) - rootBlock a m0 (k + q)).det)
    (hB : IsUnit (z • (1 : Spin) - rootBlock a m0 k).det) :
    rootProp a m0 z (k + q) * (rootBlock a m0 (k + q) - rootBlock a m0 k) * rootProp a m0 z k =
      rootProp a m0 z (k + q) - rootProp a m0 z k := by
  set A := z • (1 : Spin) - rootBlock a m0 (k + q)
  set B := z • (1 : Spin) - rootBlock a m0 k
  have hBA : B - A = rootBlock a m0 (k + q) - rootBlock a m0 k := by
    simp only [A, B]; abel
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hBinv : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  simp only [rootProp]
  change A⁻¹ * (rootBlock a m0 (k + q) - rootBlock a m0 k) * B⁻¹ = A⁻¹ - B⁻¹
  rw [← hBA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBinv, Matrix.mul_one,
    hAinv, Matrix.one_mul]

/-- `sin² x ≥ (4/π²) x²` on `|x| ≤ π/2`. -/
lemma sin_sq_lower (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * x ^ 2 ≤ Real.sin x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → 4 / Real.pi ^ 2 * y ^ 2 ≤ Real.sin y ^ 2 := by
    intro y hy0 hy1
    have h := Real.mul_le_sin hy0 hy1
    have h0 : 0 ≤ 2 / Real.pi * y := by positivity
    calc 4 / Real.pi ^ 2 * y ^ 2 = (2 / Real.pi * y) ^ 2 := by ring
      _ ≤ Real.sin y ^ 2 := pow_le_pow_left₀ h0 h 2
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · have := key (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)
    rwa [Real.sin_neg, neg_sq, neg_sq] at this

/-- The lower bound's constant. -/
def noDoublerConst : ℝ :=
  min (4 / (9 * Real.pi ^ 2)) (DetuningGap.lightGap (1 / 3) ^ 2 / (3 * Real.pi ^ 2))

/-- **No doublers on the fixed walk.** -/
theorem fixed_no_doubler (k : Fin 3 → ℝ) (hk : ∀ j, |k j| ≤ Real.pi) :
    noDoublerConst * ∑ j, k j ^ 2 ≤
      ∑ j, vector FixedWalk.fixedRates k j ^ 2 +
        DetuningGap.lightGap (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates) ^ 2 := by
  have hπ := Real.pi_pos
  have hW : W FixedWalk.fixedRates = 1 + Real.sqrt 2 := FixedWalk.fixedWilsonPoint_eq
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hg0 := (DetuningGap.gap_le (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates)).1
  have hk2 : ∑ j, k j ^ 2 ≤ 3 * Real.pi ^ 2 := by
    have : ∀ j, k j ^ 2 ≤ Real.pi ^ 2 := fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hk j) 2
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  have hc0 : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hA : ∀ j, |k j| ≤ Real.pi / 2
  · -- near zero: the kinetic vector carries the bound
    have hcos : ∀ j, 0 ≤ Real.cos (k j) := fun j =>
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (k j), hA j],
        by linarith [le_abs_self (k j), hA j]⟩
    have hv : ∀ j, 4 / (9 * Real.pi ^ 2) * k j ^ 2 ≤ vector FixedWalk.fixedRates k j ^ 2 := by
      intro j
      rw [vector_fixed]
      have hf : 1 ≤ 1 + ((∑ l, Real.cos (k l)) - Real.cos (k j)) := by
        have := Finset.single_le_sum (f := fun l => Real.cos (k l)) (fun l _ => hcos l)
          (Finset.mem_univ j)
        linarith
      have hsl := sin_sq_lower (k j) (hA j)
      have hsq : Real.sin (k j) ^ 2 ≤ (Real.sin (k j) * (1 + ((∑ l, Real.cos (k l)) -
          Real.cos (k j)))) ^ 2 := by
        rw [mul_pow]
        have h1 : 1 ≤ (1 + ((∑ l, Real.cos (k l)) - Real.cos (k j))) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.sin (k j)))
        linarith
      have e : (-(Real.sin (k j) / 3) * (1 + ((∑ l, Real.cos (k l)) - Real.cos (k j)))) ^ 2 =
          (Real.sin (k j) * (1 + ((∑ l, Real.cos (k l)) - Real.cos (k j)))) ^ 2 / 9 := by ring
      rw [e]
      have e2 : 4 / (9 * Real.pi ^ 2) * k j ^ 2 = 4 / Real.pi ^ 2 * k j ^ 2 / 9 := by ring
      rw [e2]
      linarith
    have hsum : 4 / (9 * Real.pi ^ 2) * ∑ j, k j ^ 2 ≤ ∑ j, vector FixedWalk.fixedRates k j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hv j
    have hm : noDoublerConst ≤ 4 / (9 * Real.pi ^ 2) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hm hc0
    linarith [sq_nonneg (DetuningGap.lightGap (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates))]
  · -- away from zero: the Wilson detuning carries it
    push Not at hA
    obtain ⟨j, hj⟩ := hA
    have hcj : Real.cos (k j) ≤ 0 := by
      rcases le_total 0 (k j) with h | h
      · rw [abs_of_nonneg h] at hj
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hj.le (by linarith [hk j, le_abs_self (k j)])
      · rw [abs_of_nonpos h] at hj
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hj.le
          (by linarith [hk j, neg_abs_le (k j)])
    have hc1 : ∀ l, Real.cos (k l) ≤ 1 := fun l => Real.cos_le_one _
    have hcm : ∀ l, -1 ≤ Real.cos (k l) := fun l => Real.neg_one_le_cos _
    have hprod : ∀ l m, Real.cos (k l) * Real.cos (k m) ≤ 1 := fun l m => by
      have h1 := abs_le.mpr ⟨hcm l, hc1 l⟩
      have h2 := abs_le.mpr ⟨hcm m, hc1 m⟩
      have : |Real.cos (k l) * Real.cos (k m)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
      linarith [le_abs_self (Real.cos (k l) * Real.cos (k m))]
    have hsum : ∑ l, Real.cos (k l) ≤ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have h := Finset.sum_le_sum (s := Finset.univ.erase j) fun l _ => hc1 l
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin] at h
      norm_num at h
      linarith
    have hdet : 1 / 3 ≤ W FixedWalk.fixedRates - scalar FixedWalk.fixedRates k := by
      rw [hW, scalar_fixed]
      have hP : Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) +
          Real.cos (k 1) * Real.cos (k 2) ≤ 3 := by
        linarith [hprod 0 1, hprod 0 2, hprod 1 2]
      have hS := mul_le_mul_of_nonneg_left hP hs2
      linarith
    have hgap : DetuningGap.lightGap (1 / 3) ≤
        DetuningGap.lightGap (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates) := by
      unfold DetuningGap.lightGap
      have : (1 / 3 : ℝ) ^ 2 + 1 / 4 ≤
          (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates) ^ 2 + 1 / 4 := by
        nlinarith
      linarith [Real.sqrt_le_sqrt this]
    have hg13 : 0 ≤ DetuningGap.lightGap (1 / 3) := (DetuningGap.gap_le _).1
    have hgsq : DetuningGap.lightGap (1 / 3) ^ 2 ≤
        DetuningGap.lightGap (scalar FixedWalk.fixedRates k - W FixedWalk.fixedRates) ^ 2 :=
      pow_le_pow_left₀ hg13 hgap 2
    have hm : noDoublerConst ≤ DetuningGap.lightGap (1 / 3) ^ 2 / (3 * Real.pi ^ 2) :=
      min_le_right _ _
    have hb : noDoublerConst * ∑ j, k j ^ 2 ≤ DetuningGap.lightGap (1 / 3) ^ 2 := by
      calc noDoublerConst * ∑ j, k j ^ 2
          ≤ DetuningGap.lightGap (1 / 3) ^ 2 / (3 * Real.pi ^ 2) * (3 * Real.pi ^ 2) :=
            mul_le_mul hm hk2 hc0 (by positivity)
        _ = DetuningGap.lightGap (1 / 3) ^ 2 := by field_simp
    have hv0 : 0 ≤ ∑ j, vector FixedWalk.fixedRates k j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith

end PMKAutomaton.RootFermion
