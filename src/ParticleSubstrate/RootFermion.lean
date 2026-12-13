import ParticleSubstrate.FixedWalk
import E8Action.NativeExternal
import E8Action.SpatialContinuum
import E8Action.LeadingLog
import E8Action.RealEmission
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
* `fermion_energy_uniform`: the energy itself, within `B/ν` of `√(|p|² + μ²)`
  (`RealEmission.root_close`).
* `detuneFor`, `charged_energy_uniform`, `etaBound_tendsto`: with the detuning
  `√(aμ(aμ+1))` the mass stays `μ`, and the energy readings are within `etaBound a μ R → 0`
  of `√(|p|² + μ²)` on `|pⱼ| ≤ R`: the charged lines' readings for
  `RealEmission.substrate_rate_tendsto`.
-/

noncomputable section
namespace ParticleSubstrate.RootFermion
open Matrix E8Action ConcreteFermion ParticleSubstrate.WilsonRoots Filter Topology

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
  norm_num [WilsonRoots.scalar, rootData, datumPhase, Fin.sum_univ_three, Real.cos_add, Real.cos_sub,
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

/-- **The aligned-root line is the generic line** at `v = vector a k`, `δ = scalar a k - m0`. -/
theorem root_is_line (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) :
    WilsonRoots.hamiltonian a m0 k =
      ConcreteFermion.lineHamiltonian (vector a k) (scalar a k - m0) := by
  unfold WilsonRoots.hamiltonian ConcreteFermion.lineHamiltonian WilsonRoots.kinetic
  rw [PinAction.spatial_eq_kineticVector]

theorem vector_zero (a : Fin 3 → ℝ) : vector a 0 = 0 := by
  funext j
  rw [vector_root]
  simp

theorem scalar_zero (a : Fin 3 → ℝ) : scalar a 0 = W a := by
  rw [scalar_root]
  unfold W
  simp
  ring

/-- At rest the aligned-root line and the cubic line are the same matrix, with detuning `W - m0`.
Every result about `hamiltonian 0 δ` is a result about the root line at rest. -/
theorem root_rest (a : Fin 3 → ℝ) (m0 : ℝ) :
    WilsonRoots.hamiltonian a m0 0 = ConcreteFermion.hamiltonian 0 (W a - m0) := by
  rw [root_is_line, vector_zero, scalar_zero, ConcreteFermion.rest_line]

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
      nlinarith [mul_nonneg (sub_nonneg.2 (hc1 l)) (by linarith [hcm m] : (0 : ℝ) ≤ 1 + Real.cos (k m)),
        mul_nonneg (by linarith [hcm l] : (0 : ℝ) ≤ 1 + Real.cos (k l)) (sub_nonneg.2 (hc1 m))]
    have hsum : ∑ l, Real.cos (k l) ≤ 2 := by
      have e := Finset.add_sum_erase Finset.univ (fun l => Real.cos (k l)) (Finset.mem_univ j)
      have h := Finset.sum_le_sum (s := Finset.univ.erase j) fun l _ => hc1 l
      have hc : (∑ l ∈ Finset.univ.erase j, (1 : ℝ)) = 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp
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

/-! ## The light branch's energy is the continuum's

At lattice momentum `x = a p` and Wilson detuning `δ₀ = W − m0 ≥ 0`, the light branch has
`E² = |vector|² + lightGap(scalar − m0)²` (`WilsonRoots.energy_branches`). Its mass is
`lightGap δ₀ / a`. `fermion_energy_sq`: `E²/a²` is `|p|² + (lightGap δ₀/a)²` up to
`(13/12) a² |p|⁴ + |p|² (2δ₀ + a²|p|²)((δ₀ + a²|p|²)² + δ₀²)`. With the mass held fixed,
`lightGap δ₀ = a μ`, so `δ₀ ≈ √(a μ)` and the bound vanishes as `a → 0`, uniformly for bounded `p`. -/

/-- One kinetic component against `x²`. -/
lemma term_bound {s x F X : ℝ} (hs : |s ^ 2 - x ^ 2| ≤ 3 / 4 * x ^ 4) (hx : x ^ 2 ≤ 1)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hFX : 1 - F ≤ X / 6) :
    |(s * F) ^ 2 - x ^ 2| ≤ 3 / 4 * x ^ 4 + x ^ 2 * X / 3 := by
  rw [abs_le] at hs ⊢
  have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hF2 : F ^ 2 ≤ 1 := by nlinarith
  have hF2l : 1 - X / 3 ≤ F ^ 2 := by nlinarith
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hq : 0 ≤ x ^ 2 - 3 / 4 * x ^ 4 := by nlinarith
  rw [mul_pow]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hF2l hq, mul_le_mul_of_nonneg_right
      (show x ^ 2 - 3 / 4 * x ^ 4 ≤ s ^ 2 by linarith [hs.1]) (sq_nonneg F)]
  · nlinarith [mul_le_mul_of_nonneg_left hF2 hs0]

/-- `lightGap` moves by at most the change of `δ²`. -/
lemma gap_lip (u w : ℝ) :
    |DetuningGap.lightGap u - DetuningGap.lightGap w| ≤ |u ^ 2 - w ^ 2| := by
  unfold DetuningGap.lightGap
  set A := u ^ 2 + 1 / 4
  set B := w ^ 2 + 1 / 4
  have hA : 1 / 2 ≤ Real.sqrt A := Real.le_sqrt_of_sq_le (by simp only [A]; nlinarith [sq_nonneg u])
  have hB : 1 / 2 ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (by simp only [B]; nlinarith [sq_nonneg w])
  have hsA := Real.sq_sqrt (show 0 ≤ A by positivity)
  have hsB := Real.sq_sqrt (show 0 ≤ B by positivity)
  have e : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = u ^ 2 - w ^ 2 := by
    nlinarith
  have hpos : 1 ≤ Real.sqrt A + Real.sqrt B := by linarith
  rw [show Real.sqrt A - 1 / 2 - (Real.sqrt B - 1 / 2) = Real.sqrt A - Real.sqrt B by ring, ← e,
    abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt A + Real.sqrt B)]
  nlinarith [abs_nonneg (Real.sqrt A - Real.sqrt B)]

set_option maxHeartbeats 1600000 in
/-- **The light branch's energy is the continuum's.** -/
theorem fermion_energy_sq {a m0 : ℝ} (ha : 0 < a) (p : Fin 3 → ℝ) (hp : ∀ j, |a * p j| ≤ 1)
    (hδ0 : 0 ≤ W FixedWalk.fixedRates - m0) (E : ℝ)
    (hE : E ^ 2 = ∑ j, vector FixedWalk.fixedRates (fun i => a * p i) j ^ 2 +
      DetuningGap.lightGap (scalar FixedWalk.fixedRates (fun i => a * p i) - m0) ^ 2) :
    |E ^ 2 / a ^ 2 - (SpatialContinuum.psq p +
        (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2)| ≤
      13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p * (2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) *
          (((W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) ^ 2 +
            (W FixedWalk.fixedRates - m0) ^ 2) := by
  set δ0 := W FixedWalk.fixedRates - m0 with hδ0def
  set P := SpatialContinuum.psq p with hPdef
  have ha2 : 0 < a ^ 2 := by positivity
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => sq_nonneg _
  set x : Fin 3 → ℝ := fun i => a * p i with hxdef
  have hX : ∑ j, x j ^ 2 = a ^ 2 * P := by
    simp only [hxdef, hPdef, SpatialContinuum.psq, mul_pow, Finset.mul_sum]
  have hx1 : ∀ j, x j ^ 2 ≤ 1 := fun j => by
    have := hp j
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have hgap : ∀ j, 0 ≤ 1 - Real.cos (x j) ∧ 1 - Real.cos (x j) ≤ x j ^ 2 / 2 := fun j =>
    ⟨by linarith [Real.cos_le_one (x j)], by linarith [(LeadingLog.cos_gap (x j)).1]⟩
  -- the kinetic part
  have hK : |∑ j, vector FixedWalk.fixedRates x j ^ 2 - a ^ 2 * P| ≤ 13 / 12 * (a ^ 2 * P) ^ 2 := by
    have hF : ∀ j, vector FixedWalk.fixedRates x j =
        -(Real.sin (x j) * ((1 + ((∑ l, Real.cos (x l)) - Real.cos (x j))) / 3)) := fun j => by
      rw [vector_fixed]; ring
    have hXle : a ^ 2 * P ≤ 3 := by
      rw [← hX, Fin.sum_univ_three]; linarith [hx1 0, hx1 1, hx1 2]
    have hT : ∑ l, (1 - Real.cos (x l)) ≤ a ^ 2 * P / 2 := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun l _ => (hgap l).2
      rw [← Finset.sum_div, hX] at h
      exact h
    have hS : ∑ l, (1 - Real.cos (x l)) = 3 - ∑ l, Real.cos (x l) := by
      rw [Finset.sum_sub_distrib]; simp
    have hterm : ∀ j, |vector FixedWalk.fixedRates x j ^ 2 - x j ^ 2| ≤
        3 / 4 * x j ^ 4 + x j ^ 2 * (a ^ 2 * P) / 3 := by
      intro j
      rw [hF j, neg_sq]
      have hone : 1 - Real.cos (x j) ≤ ∑ l, (1 - Real.cos (x l)) :=
        Finset.single_le_sum (f := fun l => 1 - Real.cos (x l)) (fun l _ => (hgap l).1)
          (Finset.mem_univ j)
      have hcj := Real.cos_le_one (x j)
      apply term_bound (SpatialContinuum.sin_sq_close (x j) (hp j)) (hx1 j)
      all_goals linarith
    have hx4 : ∑ j, x j ^ 4 ≤ (∑ j, x j ^ 2) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)),
        mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 2)), mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))]
    have htot : |∑ j, (vector FixedWalk.fixedRates x j ^ 2 - x j ^ 2)| ≤
        ∑ j, (3 / 4 * x j ^ 4 + x j ^ 2 * (a ^ 2 * P) / 3) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
    rw [Finset.sum_sub_distrib, hX] at htot
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hX] at htot
    rw [hX] at hx4
    nlinarith [htot, hx4]
  -- the gap part
  have hscal := scalar_fixed x
  have hW : W FixedWalk.fixedRates = 1 + Real.sqrt 2 := FixedWalk.fixedWilsonPoint_eq
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set ε := W FixedWalk.fixedRates - scalar FixedWalk.fixedRates x with hεdef
  have hε : 0 ≤ ε ∧ ε ≤ a ^ 2 * P := by
    have g0 := hgap 0
    have g1 := hgap 1
    have g2 := hgap 2
    have hX3 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = a ^ 2 * P := by rw [← hX, Fin.sum_univ_three]
    have pr : ∀ i l, 0 ≤ 1 - Real.cos (x i) * Real.cos (x l) ∧
        1 - Real.cos (x i) * Real.cos (x l) ≤ (1 - Real.cos (x i)) + (1 - Real.cos (x l)) := by
      intro i l
      have hi := (hgap i).1
      have hl := (hgap l).1
      have ci := Real.neg_one_le_cos (x i)
      have cl := Real.neg_one_le_cos (x l)
      constructor
      · nlinarith [mul_nonneg hi (by linarith : (0 : ℝ) ≤ 1 + Real.cos (x l)),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.cos (x i)) hl]
      · nlinarith [mul_nonneg hi hl]
    have e : ε = 1 / 3 * ((1 - Real.cos (x 0)) + (1 - Real.cos (x 1)) + (1 - Real.cos (x 2))) +
        Real.sqrt 2 / 3 * ((1 - Real.cos (x 0) * Real.cos (x 1)) +
          (1 - Real.cos (x 0) * Real.cos (x 2)) + (1 - Real.cos (x 1) * Real.cos (x 2))) := by
      rw [hεdef, hW, hscal, Fin.sum_univ_three]; ring
    have hpairs := add_le_add (add_le_add (pr 0 1).2 (pr 0 2).2) (pr 1 2).2
    have hpairs0 := add_nonneg (add_nonneg (pr 0 1).1 (pr 0 2).1) (pr 1 2).1
    have hm := mul_le_mul_of_nonneg_left hpairs (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 3)
    have hm0 := mul_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 3) hpairs0
    have hT : (1 - Real.cos (x 0)) + (1 - Real.cos (x 1)) + (1 - Real.cos (x 2)) ≤ a ^ 2 * P / 2 := by
      linarith [g0.2, g1.2, g2.2]
    have hT0 : 0 ≤ (1 - Real.cos (x 0)) + (1 - Real.cos (x 1)) + (1 - Real.cos (x 2)) := by
      linarith [g0.1, g1.1, g2.1]
    have hsT := mul_le_mul_of_nonneg_left hT hs2
    rw [e]
    constructor
    · linarith
    · nlinarith
  have hδ : scalar FixedWalk.fixedRates x - m0 = δ0 - ε := by rw [hεdef, hδ0def]; ring
  set g1 := DetuningGap.lightGap (δ0 - ε)
  set g0 := DetuningGap.lightGap δ0
  have hg1 := DetuningGap.gap_le (δ0 - ε)
  have hg0 := DetuningGap.gap_le δ0
  have hdiff : |g1 - g0| ≤ ε * (2 * δ0 + ε) := by
    refine (gap_lip _ _).trans ?_
    rw [show (δ0 - ε) ^ 2 - δ0 ^ 2 = ε * (ε - 2 * δ0) by ring, abs_mul, abs_of_nonneg hε.1]
    exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [hε.1]) hε.1
  have hsumg : g1 + g0 ≤ (δ0 + ε) ^ 2 + δ0 ^ 2 := by
    have : (δ0 - ε) ^ 2 ≤ (δ0 + ε) ^ 2 := by nlinarith [hε.1]
    linarith [hg1.2, hg0.2]
  have hG : |g1 ^ 2 - g0 ^ 2| ≤ ε * (2 * δ0 + ε) * ((δ0 + ε) ^ 2 + δ0 ^ 2) := by
    rw [show g1 ^ 2 - g0 ^ 2 = (g1 - g0) * (g1 + g0) by ring, abs_mul,
      abs_of_nonneg (by linarith [hg1.1, hg0.1] : 0 ≤ g1 + g0)]
    exact mul_le_mul hdiff hsumg (by linarith [hg1.1, hg0.1])
      (mul_nonneg hε.1 (by linarith [hε.1]))
  have hG' : ε * (2 * δ0 + ε) * ((δ0 + ε) ^ 2 + δ0 ^ 2) ≤
      a ^ 2 * P * (2 * δ0 + a ^ 2 * P) * ((δ0 + a ^ 2 * P) ^ 2 + δ0 ^ 2) := by
    have h1 : 2 * δ0 + ε ≤ 2 * δ0 + a ^ 2 * P := by linarith [hε.2]
    have h2 : (δ0 + ε) ^ 2 + δ0 ^ 2 ≤ (δ0 + a ^ 2 * P) ^ 2 + δ0 ^ 2 := by
      nlinarith [hε.1, hε.2]
    have h3 := mul_le_mul hε.2 h1 (by linarith [hε.1]) (by positivity)
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  -- assemble
  rw [hδ] at hE
  have e : E ^ 2 / a ^ 2 - (P + (g0 / a) ^ 2) =
      (∑ j, vector FixedWalk.fixedRates x j ^ 2 - a ^ 2 * P) / a ^ 2 + (g1 ^ 2 - g0 ^ 2) / a ^ 2 := by
    rw [hE]; field_simp; ring
  rw [e]
  have b1 : |(∑ j, vector FixedWalk.fixedRates x j ^ 2 - a ^ 2 * P) / a ^ 2| ≤ 13 / 12 * a ^ 2 * P ^ 2 := by
    rw [abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
    nlinarith [hK]
  have b2 : |(g1 ^ 2 - g0 ^ 2) / a ^ 2| ≤
      P * (2 * δ0 + a ^ 2 * P) * ((δ0 + a ^ 2 * P) ^ 2 + δ0 ^ 2) := by
    rw [abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
    nlinarith [hG, hG']
  exact (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The light-branch energy itself is uniformly the continuum's.** From the squared bound
`fermion_energy_sq` and `RealEmission.root_close`, at `τ = a` and with the continuum energy above
the floor `ν`. -/
theorem fermion_energy_uniform {a m0 : ℝ} (ha : 0 < a) (p : Fin 3 → ℝ)
    (hp : ∀ j, |a * p j| ≤ 1) (hδ0 : 0 ≤ W FixedWalk.fixedRates - m0) (E : ℝ)
    (hE : E ^ 2 = ∑ j, vector FixedWalk.fixedRates (fun i => a * p i) j ^ 2 +
      DetuningGap.lightGap (scalar FixedWalk.fixedRates (fun i => a * p i) - m0) ^ 2)
    (hE0 : 0 ≤ E) {ν : ℝ} (hν : 0 < ν)
    (hνy : ν ≤ Real.sqrt (SpatialContinuum.psq p +
      (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2)) :
    |E / a - Real.sqrt (SpatialContinuum.psq p +
        (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2)| ≤
      (13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p *
          (2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) *
          (((W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) ^ 2 +
            (W FixedWalk.fixedRates - m0) ^ 2)) / ν := by
  set y : ℝ := Real.sqrt (SpatialContinuum.psq p +
    (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2) with hydef
  have hP0 : 0 ≤ SpatialContinuum.psq p := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hyarg : 0 ≤ SpatialContinuum.psq p +
      (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2 :=
    add_nonneg hP0 (sq_nonneg _)
  have hy0 : 0 < y := hν.trans_le hνy
  have hsq : |(E / a) ^ 2 - y ^ 2| ≤
      13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p *
          (2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) *
          (((W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) ^ 2 +
            (W FixedWalk.fixedRates - m0) ^ 2) := by
    have hmain := fermion_energy_sq ha p hp hδ0 E hE
    have hy2 : y ^ 2 = SpatialContinuum.psq p +
        (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2 := by
      rw [hydef, Real.sq_sqrt hyarg]
    have hleft : (E / a) ^ 2 - y ^ 2 = E ^ 2 / a ^ 2 -
        (SpatialContinuum.psq p +
          (DetuningGap.lightGap (W FixedWalk.fixedRates - m0) / a) ^ 2) := by
      rw [div_pow, hy2, div_pow]
    rw [hleft]
    exact hmain
  have hB : 0 ≤
      13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p *
          (2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) *
          (((W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) ^ 2 +
            (W FixedWalk.fixedRates - m0) ^ 2) := by
    have hsq0 : 0 ≤ ((W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) ^ 2 +
        (W FixedWalk.fixedRates - m0) ^ 2 := by positivity
    have hcoef : 0 ≤ 2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p := by
      nlinarith [hδ0, mul_nonneg ha2 hP0]
    have hmid : 0 ≤ SpatialContinuum.psq p *
        (2 * (W FixedWalk.fixedRates - m0) + a ^ 2 * SpatialContinuum.psq p) :=
      mul_nonneg hP0 hcoef
    exact add_nonneg (by positivity) (mul_nonneg hmid hsq0)
  exact (RealEmission.root_close (div_nonneg hE0 ha.le) hy0 hsq).trans
    (div_le_div_of_nonneg_left hB hν hνy)

/-- Detuning that keeps the light-branch mass at `μ` as the spacing changes. -/
def detuneFor (a μ : ℝ) : ℝ := Real.sqrt (a * μ * (a * μ + 1))

theorem lightGap_detuneFor {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    DetuningGap.lightGap (detuneFor a μ) = a * μ := by
  have harg : 0 ≤ a * μ * (a * μ + 1) := by
    exact mul_nonneg (mul_nonneg ha hμ) (by nlinarith [mul_nonneg ha hμ])
  have hquad : a * μ * (a * μ + 1) + 1 / 4 = (a * μ + 1 / 2) ^ 2 := by ring
  have hg : 0 ≤ a * μ + 1 / 2 := by nlinarith [mul_nonneg ha hμ]
  unfold DetuningGap.lightGap detuneFor
  rw [Real.sq_sqrt harg, hquad, Real.sqrt_sq hg]
  ring

theorem detuneFor_nonneg (a μ : ℝ) : 0 ≤ detuneFor a μ := Real.sqrt_nonneg _

/-- The crude energy-error bound with the mass held at `μ`, on `|p| ≤ R`. -/
def etaBound (a μ R : ℝ) : ℝ :=
  (13 / 12 * a ^ 2 * (3 * R ^ 2) ^ 2 +
    3 * R ^ 2 * (2 * detuneFor a μ + a ^ 2 * (3 * R ^ 2)) *
      ((detuneFor a μ + a ^ 2 * (3 * R ^ 2)) ^ 2 + detuneFor a μ ^ 2)) / μ

set_option maxHeartbeats 1600000 in
/-- **The charged-line energy readings converge with the mass held fixed.** -/
theorem charged_energy_uniform {a μ R : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hR : 0 ≤ R)
    (haR : a * R ≤ 1) (p : Fin 3 → ℝ) (hp : ∀ j, |p j| ≤ R) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : E ^ 2 = ∑ j, vector FixedWalk.fixedRates (fun i => a * p i) j ^ 2 +
      DetuningGap.lightGap (scalar FixedWalk.fixedRates (fun i => a * p i) -
        (W FixedWalk.fixedRates - detuneFor a μ)) ^ 2) :
    |E / a - Real.sqrt (SpatialContinuum.psq p + μ ^ 2)| ≤ etaBound a μ R := by
  have hR0 : 0 ≤ R := hR
  set δ : ℝ := detuneFor a μ with hδdef
  have hδ0 : 0 ≤ δ := detuneFor_nonneg a μ
  have hgapδ : DetuningGap.lightGap δ = a * μ := lightGap_detuneFor ha.le hμ.le
  have hWδ : W FixedWalk.fixedRates - (W FixedWalk.fixedRates - δ) = δ := by ring
  have hp1 : ∀ j, |a * p j| ≤ 1 := by
    intro j
    rw [abs_mul, abs_of_nonneg ha.le]
    calc a * |p j| ≤ a * R := mul_le_mul_of_nonneg_left (hp j) ha.le
      _ ≤ 1 := haR
  have hP0 : 0 ≤ SpatialContinuum.psq p := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hμy : μ ≤ Real.sqrt (SpatialContinuum.psq p + μ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hP0, sq_nonneg μ]
  have hmassδ : (DetuningGap.lightGap (detuneFor a μ) / a) ^ 2 = μ ^ 2 := by
    rw [← hδdef, hgapδ, mul_div_cancel_left₀ _ ha.ne']
  have hμy' : μ ≤ Real.sqrt (SpatialContinuum.psq p +
      (DetuningGap.lightGap (W FixedWalk.fixedRates -
        (W FixedWalk.fixedRates - δ)) / a) ^ 2) := by
    rw [hWδ, hgapδ]
    have hdiv : (a * μ / a) ^ 2 = μ ^ 2 := by field_simp [ha.ne']
    simpa [hdiv] using hμy
  have hδ0' : 0 ≤ W FixedWalk.fixedRates - (W FixedWalk.fixedRates - δ) := by
    rwa [hWδ]
  have huniform := fermion_energy_uniform ha p hp1 hδ0' E (by
    simpa [hWδ, hδdef] using hE) hE0 hμ hμy'
  have huniform' : |E / a - Real.sqrt (SpatialContinuum.psq p + μ ^ 2)| ≤
      (13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p * (2 * δ + a ^ 2 * SpatialContinuum.psq p) *
          ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2)) / μ := by
    simpa [hmassδ, hδdef] using huniform
  have hPle : SpatialContinuum.psq p ≤ 3 * R ^ 2 := by
    have hsum : SpatialContinuum.psq p = ∑ j, p j ^ 2 := rfl
    rw [hsum, Fin.sum_univ_three]
    have h0 : p 0 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp 0) 2
    have h1 : p 1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp 1) 2
    have h2 : p 2 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp 2) 2
    linarith
  have hQ0 : 0 ≤ 3 * R ^ 2 := by nlinarith [hR0, sq_nonneg R]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hcoefP : 0 ≤ 2 * δ + a ^ 2 * SpatialContinuum.psq p := by
    nlinarith [hδ0, mul_nonneg ha2 hP0]
  have hcoefQ : 0 ≤ 2 * δ + a ^ 2 * (3 * R ^ 2) := by
    nlinarith [hδ0, mul_nonneg ha2 hQ0]
  have hinnerP0 : 0 ≤ δ + a ^ 2 * SpatialContinuum.psq p := by
    nlinarith [hδ0, mul_nonneg ha2 hP0]
  have hinner_le : (δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2 ≤
      (δ + a ^ 2 * (3 * R ^ 2)) ^ 2 + δ ^ 2 := by
    have h1 : δ + a ^ 2 * SpatialContinuum.psq p ≤ δ + a ^ 2 * (3 * R ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hPle ha2]
    nlinarith [pow_le_pow_left₀ hinnerP0 h1 2]
  have hterm1 : 13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 ≤
      13 / 12 * a ^ 2 * (3 * R ^ 2) ^ 2 := by
    nlinarith [pow_le_pow_left₀ hP0 hPle 2, ha2]
  have hterm2 : SpatialContinuum.psq p *
        (2 * δ + a ^ 2 * SpatialContinuum.psq p) *
          ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2) ≤
      3 * R ^ 2 * (2 * δ + a ^ 2 * (3 * R ^ 2)) *
        ((δ + a ^ 2 * (3 * R ^ 2)) ^ 2 + δ ^ 2) := by
    calc SpatialContinuum.psq p *
          (2 * δ + a ^ 2 * SpatialContinuum.psq p) *
            ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2)
        ≤ (3 * R ^ 2) * (2 * δ + a ^ 2 * SpatialContinuum.psq p) *
            ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPle hcoefP)
            (by positivity)
      _ ≤ (3 * R ^ 2) * (2 * δ + a ^ 2 * (3 * R ^ 2)) *
            ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hPle ha2])
              hQ0) (by positivity)
      _ ≤ (3 * R ^ 2) * (2 * δ + a ^ 2 * (3 * R ^ 2)) *
            ((δ + a ^ 2 * (3 * R ^ 2)) ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_le
            (mul_nonneg hQ0 hcoefQ)
  have hnum : (13 / 12 * a ^ 2 * SpatialContinuum.psq p ^ 2 +
        SpatialContinuum.psq p * (2 * δ + a ^ 2 * SpatialContinuum.psq p) *
          ((δ + a ^ 2 * SpatialContinuum.psq p) ^ 2 + δ ^ 2)) ≤
      (13 / 12 * a ^ 2 * (3 * R ^ 2) ^ 2 +
        3 * R ^ 2 * (2 * δ + a ^ 2 * (3 * R ^ 2)) *
          ((δ + a ^ 2 * (3 * R ^ 2)) ^ 2 + δ ^ 2)) := by
    linarith [hterm1, hterm2]
  refine huniform'.trans ?_
  rw [etaBound, hδdef]
  exact div_le_div_of_nonneg_right hnum hμ.le

set_option maxHeartbeats 1600000 in
theorem etaBound_tendsto {μ R : ℝ} (hμ : 0 < μ) :
    Tendsto (fun a => etaBound a μ R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have _ : μ ≠ 0 := hμ.ne'
  have hcont : Continuous (fun a => etaBound a μ R) := by
    unfold etaBound detuneFor
    fun_prop
  have h0 : etaBound 0 μ R = 0 := by
    simp [etaBound, detuneFor]
  have h : Tendsto (fun a => etaBound a μ R) (nhds 0) (nhds (etaBound 0 μ R)) :=
    hcont.tendsto 0
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

end ParticleSubstrate.RootFermion
