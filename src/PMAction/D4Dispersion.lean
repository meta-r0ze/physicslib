import PMAction.ZoneBound
import PMAction.SpatialContinuum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The D₄ substrate's energies: the pole of its symbol in the time direction

Every line on the substrate has the D₄ link Laplacian's symbol, the same one the loops use
(`LeadingLog.symbol`, over the 24 roots). In the coordinate sector split `3 + 1`, one axis is
time (`PMSubstrate.Derived.one_time`). A state's energy is where its propagator has a pole in
that direction: the symbol continued to imaginary time momentum.

* `symbol_eq_rootPoly`: the symbol is a polynomial in the four cosines `cᵢ = cos(a wᵢ)`,
  `6 a² symbol = 2 (12 + Σ cᵢ² − (Σ cᵢ)²)` (`ZoneBound.root_cos_sum`).
* `contSymbol`: so the continuation `k₀ → iE` replaces `c₀` by `C = cosh(a E)`.
  `contSymbol_real`: at real time momentum it is the symbol plus the mass term.
* `poleCosh`: the pole `contSymbol = 0` has the closed form
  `C = (12 + q − σ² + 3 a² m²)/(2σ)`, `σ = Σⱼ cos(a kⱼ)`, `q = Σⱼ cos²(a kⱼ)` over the three
  spatial axes (`pole_zero`).
* `pole_uniform`: `2(C − 1)/a²` is `|k|² + m²` up to `a² (3/8 |k|⁴ + 1/4 |k|² m²)` while
  `a² |k|² ≤ 2`. The bound is relative: it vanishes with `|k|` for a massless line.
* `cosh_energy`: an energy `E ≥ 0` with `cosh(a E) = C` has `D/C ≤ E² ≤ D`, `D = 2(C − 1)/a²`.
* `energy_sq_uniform`: hence `|E² − (|k|² + m²)| ≤ a² (B + D²/2)`, `B` the bound above.
* `photon_floor`: a massless line has `E² ≥ |k|²/4` while `a² |k|² ≤ 1`.

The spatial momenta are the coordinate torus's (`FinitePolarization`'s `Fin 4 → ZMod N` grid:
spatial labels in `ℤ³`, `StateCounting`). Nothing here is chosen: the dispersion is the loops'.
-/

noncomputable section
namespace PMAction.D4Dispersion
open Real PMAction.LeadingLog PMAction.SpatialContinuum

/-- `6 a²` times the symbol, as a polynomial in the four cosines. -/
def rootPoly (c : Fin 4 → ℝ) : ℝ := 2 * (12 + ∑ i, c i ^ 2 - (∑ i, c i) ^ 2)

/-- **The D₄ symbol is a polynomial in the cosines.** -/
theorem symbol_eq_rootPoly (a : ℝ) (w : Fin 4 → ℝ) :
    symbol a w = rootPoly (fun i => cos (a * w i)) / (6 * a ^ 2) := by
  have hrk : ∀ r, a * rk r w = rk r (fun i => a * w i) := fun r => by
    unfold rk
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold symbol rootPoly
  simp only [hrk]
  rw [ZoneBound.root_cos_sum]

/-- The symbol continued in the time direction: `c₀` replaced by `C`, plus the mass term. -/
def contSymbol (a m C : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  rootPoly (Fin.cons C (fun j => cos (a * k j))) / (6 * a ^ 2) + m ^ 2

/-- **At real time momentum the continuation is the symbol.** -/
theorem contSymbol_real (a m k₀ : ℝ) (k : Fin 3 → ℝ) :
    contSymbol a m (cos (a * k₀)) k = symbol a (Fin.cons k₀ k) + m ^ 2 := by
  rw [symbol_eq_rootPoly]
  unfold contSymbol
  congr 3
  funext i
  induction i using Fin.cases <;> simp

/-- The pole's `cosh(a E)`. -/
def poleCosh (a m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (12 + ∑ j, cos (a * k j) ^ 2 - (∑ j, cos (a * k j)) ^ 2 + 3 * a ^ 2 * m ^ 2) /
    (2 * ∑ j, cos (a * k j))

/-- **The pole.** -/
theorem pole_zero {a : ℝ} (ha : a ≠ 0) (m : ℝ) (k : Fin 3 → ℝ)
    (hσ : ∑ j, cos (a * k j) ≠ 0) : contSymbol a m (poleCosh a m k) k = 0 := by
  unfold contSymbol rootPoly poleCosh
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, add_zero] at hσ ⊢
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **The pole is `|k|² + m²` up to `O(a²)`, relatively.** -/
theorem pole_uniform {a : ℝ} (ha : 0 < a) (m : ℝ) (k : Fin 3 → ℝ) (hX : a ^ 2 * psq k ≤ 2) :
    |2 * (poleCosh a m k - 1) / a ^ 2 - (psq k + m ^ 2)| ≤
      a ^ 2 * (3 / 8 * psq k ^ 2 + 1 / 4 * psq k * m ^ 2) := by
  have g0 := cos_gap (a * k 0)
  have g1 := cos_gap (a * k 1)
  have g2 := cos_gap (a * k 2)
  have c0 := cos_le_one (a * k 0)
  have c1 := cos_le_one (a * k 1)
  have c2 := cos_le_one (a * k 2)
  simp only [poleCosh, psq, Fin.sum_univ_three] at hX ⊢
  set s0 := 1 - cos (a * k 0) with hs0
  set s1 := 1 - cos (a * k 1) with hs1
  set s2 := 1 - cos (a * k 2) with hs2
  have e0 : cos (a * k 0) = 1 - s0 := by rw [hs0]; ring
  have e1 : cos (a * k 1) = 1 - s1 := by rw [hs1]; ring
  have e2 : cos (a * k 2) = 1 - s2 := by rw [hs2]; ring
  rw [e0, e1, e2]
  have ha2 : a ≠ 0 := ha.ne'
  have n0 : 0 ≤ s0 := by linarith
  have n1 : 0 ≤ s1 := by linarith
  have n2 : 0 ≤ s2 := by linarith
  set p0 := (a * k 0) ^ 2 with hp0
  set p1 := (a * k 1) ^ 2 with hp1
  set p2 := (a * k 2) ^ 2 with hp2
  have q0 : (a * k 0) ^ 4 = p0 ^ 2 := by rw [hp0]; ring
  have q1 : (a * k 1) ^ 4 = p1 ^ 2 := by rw [hp1]; ring
  have q2 : (a * k 2) ^ 4 = p2 ^ 2 := by rw [hp2]; ring
  rw [q0] at g0
  rw [q1] at g1
  rw [q2] at g2
  have hp0n : 0 ≤ p0 := sq_nonneg _
  have hp1n : 0 ≤ p1 := sq_nonneg _
  have hp2n : 0 ≤ p2 := sq_nonneg _
  have hX' : p0 + p1 + p2 = a ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by rw [hp0, hp1, hp2]; ring
  have hXle : p0 + p1 + p2 ≤ 2 := by rw [hX']; exact hX
  have hS1u : s0 + s1 + s2 ≤ (p0 + p1 + p2) / 2 := by linarith [g0.1, g1.1, g2.1]
  have hS1l : (p0 + p1 + p2) / 2 - (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) / 24 ≤ s0 + s1 + s2 := by
    linarith [g0.2, g1.2, g2.2]
  have hsq : ∀ s p : ℝ, 0 ≤ s → s ≤ p / 2 → s ^ 2 ≤ p ^ 2 / 4 := fun s p hs hsp => by
    have := pow_le_pow_left₀ hs hsp 2
    linarith [show (p / 2) ^ 2 = p ^ 2 / 4 by ring]
  have hS2 : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 ≤ (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) / 4 := by
    have := hsq s0 p0 n0 (by linarith [g0.1])
    have := hsq s1 p1 n1 (by linarith [g1.1])
    have := hsq s2 p2 n2 (by linarith [g2.1])
    linarith
  have hX4 : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ (p0 + p1 + p2) ^ 2 := by
    nlinarith [mul_nonneg hp0n hp1n, mul_nonneg hp0n hp2n, mul_nonneg hp1n hp2n]
  have hσ : 2 ≤ (1 - s0) + (1 - s1) + (1 - s2) := by linarith
  have hσne : (1 - s0) + (1 - s1) + (1 - s2) ≠ 0 := by linarith
  have hM : 0 ≤ a ^ 2 * m ^ 2 := by positivity
  have key : 2 * ((12 + ((1 - s0) ^ 2 + (1 - s1) ^ 2 + (1 - s2) ^ 2) -
        ((1 - s0) + (1 - s1) + (1 - s2)) ^ 2 + 3 * a ^ 2 * m ^ 2) /
          (2 * ((1 - s0) + (1 - s1) + (1 - s2))) - 1) / a ^ 2 -
        (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + m ^ 2) =
      (6 * (s0 + s1 + s2) - 3 * (a ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) +
        (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) - (s0 + s1 + s2) ^ 2 +
        (s0 + s1 + s2) * (a ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) +
        (s0 + s1 + s2) * (a ^ 2 * m ^ 2)) / (a ^ 2 * ((1 - s0) + (1 - s1) + (1 - s2))) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha2) hσne)]
    first | (field_simp; ring) | field_simp
  rw [key, abs_div, abs_of_pos (mul_pos (pow_pos ha 2) (by linarith : (0 : ℝ) <
    (1 - s0) + (1 - s1) + (1 - s2))), div_le_iff₀ (mul_pos (pow_pos ha 2) (by linarith : (0 : ℝ) <
    (1 - s0) + (1 - s1) + (1 - s2)))]
  rw [← hX']
  have hX0 : 0 ≤ p0 + p1 + p2 := by positivity
  have hSX : (s0 + s1 + s2) * (p0 + p1 + p2) ≤ (p0 + p1 + p2) / 2 * (p0 + p1 + p2) :=
    mul_le_mul_of_nonneg_right hS1u hX0
  have hSM : (s0 + s1 + s2) * (a ^ 2 * m ^ 2) ≤ (p0 + p1 + p2) / 2 * (a ^ 2 * m ^ 2) :=
    mul_le_mul_of_nonneg_right hS1u hM
  have hSX0 : 0 ≤ (s0 + s1 + s2) * (p0 + p1 + p2) := mul_nonneg (by linarith) hX0
  have hSM0 : 0 ≤ (s0 + s1 + s2) * (a ^ 2 * m ^ 2) := mul_nonneg (by linarith) hM
  have hS1sq : (s0 + s1 + s2) ^ 2 ≤ ((p0 + p1 + p2) / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hS1u 2
  have hXM : 0 ≤ (p0 + p1 + p2) * (a ^ 2 * m ^ 2) := mul_nonneg hX0 hM
  have hN : |6 * (s0 + s1 + s2) - 3 * (p0 + p1 + p2) + (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) -
      (s0 + s1 + s2) ^ 2 + (s0 + s1 + s2) * (p0 + p1 + p2) + (s0 + s1 + s2) * (a ^ 2 * m ^ 2)| ≤
      3 / 4 * (p0 + p1 + p2) ^ 2 + 1 / 2 * (p0 + p1 + p2) * (a ^ 2 * m ^ 2) := by
    rw [abs_le]
    constructor
    · linarith [sq_nonneg s0, sq_nonneg s1, sq_nonneg s2, sq_nonneg (p0 + p1 + p2), hS1l, hX4,
        hS1sq, hSX0, hSM0, hXM]
    · linarith [sq_nonneg (s0 + s1 + s2), hS1u, hS2, hSX, hSM, hX4]
  have hRHS : 3 / 4 * (p0 + p1 + p2) ^ 2 + 1 / 2 * (p0 + p1 + p2) * (a ^ 2 * m ^ 2) ≤
      a ^ 2 * (3 / 8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 +
        1 / 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * m ^ 2) *
        (a ^ 2 * ((1 - s0) + (1 - s1) + (1 - s2))) := by
    have hB : 0 ≤ a ^ 2 * (3 / 8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 +
        1 / 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * m ^ 2) * a ^ 2 := by positivity
    have e : 3 / 4 * (p0 + p1 + p2) ^ 2 + 1 / 2 * (p0 + p1 + p2) * (a ^ 2 * m ^ 2) =
        a ^ 2 * (3 / 8 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 +
          1 / 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * m ^ 2) * a ^ 2 * 2 := by
      rw [hX']; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hσ hB
    linarith
  linarith

/-- **An energy from its `cosh`.** `E ≥ 0` with `cosh(a E) = C`: `D/C ≤ E² ≤ D`, `D = 2(C−1)/a²`. -/
theorem cosh_energy {a E C : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (hC : Real.cosh (a * E) = C) :
    E ^ 2 ≤ 2 * (C - 1) / a ^ 2 ∧ 2 * (C - 1) / a ^ 2 / C ≤ E ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hC1 : 1 ≤ C := hC ▸ Real.one_le_cosh (a * E)
  have hC0 : 0 < C := by linarith
  constructor
  · have ht : Real.cosh (a * E) = 1 + 2 * Real.sinh (a * E / 2) ^ 2 := by
      have h := Real.cosh_two_mul (a * E / 2)
      rw [show 2 * (a * E / 2) = a * E by ring, Real.cosh_sq] at h
      linarith
    have hs : a * E / 2 ≤ Real.sinh (a * E / 2) := Real.self_le_sinh_iff.mpr (by positivity)
    have hs2 : (a * E / 2) ^ 2 ≤ Real.sinh (a * E / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    rw [le_div_iff₀ ha2]
    nlinarith
  · have hexp : C ≤ Real.exp ((a * E) ^ 2 / 2) := hC ▸ Real.cosh_le_exp_half_sq (a * E)
    have hlog : Real.log C ≤ (a * E) ^ 2 / 2 := (Real.log_le_iff_le_exp hC0).mpr hexp
    have h3 : 1 - C⁻¹ ≤ (a * E) ^ 2 / 2 := (Real.one_sub_inv_le_log_of_pos hC0).trans hlog
    have h4 := mul_le_mul_of_nonneg_right h3 hC0.le
    rw [sub_mul, inv_mul_cancel₀ hC0.ne', one_mul] at h4
    rw [div_div, div_le_iff₀ (mul_pos ha2 hC0)]
    nlinarith

/-- **The energy's square is uniformly `|k|² + m²`.** -/
theorem energy_sq_uniform {a : ℝ} (ha : 0 < a) (m : ℝ) (k : Fin 3 → ℝ) (hX : a ^ 2 * psq k ≤ 2)
    (E : ℝ) (hE : 0 ≤ E) (hC : Real.cosh (a * E) = poleCosh a m k) :
    |E ^ 2 - (psq k + m ^ 2)| ≤ a ^ 2 * ((3 / 8 * psq k ^ 2 + 1 / 4 * psq k * m ^ 2) +
      (2 * (poleCosh a m k - 1) / a ^ 2) ^ 2 / 2) := by
  have hP := pole_uniform ha m k hX
  set C := poleCosh a m k
  set D := 2 * (C - 1) / a ^ 2 with hD
  have ha2 : 0 < a ^ 2 := by positivity
  have hC1 : 1 ≤ C := hC ▸ Real.one_le_cosh (a * E)
  have hC0 : 0 < C := by linarith
  obtain ⟨hu, hl⟩ := cosh_energy ha hE hC
  have hD0 : 0 ≤ D := div_nonneg (by linarith) ha2.le
  have hCm : C - 1 = a ^ 2 * D / 2 := by rw [hD]; first | (field_simp; ring) | field_simp
  have hgap : D - D / C ≤ a ^ 2 * D ^ 2 / 2 := by
    have : D - D / C = D * (C - 1) / C := by first | (field_simp; ring) | field_simp
    rw [this]
    calc D * (C - 1) / C ≤ D * (C - 1) :=
          div_le_self (mul_nonneg hD0 (by linarith)) hC1
      _ = a ^ 2 * D ^ 2 / 2 := by rw [hCm]; ring
  rw [abs_le] at hP ⊢
  have hD2 : 0 ≤ a ^ 2 * D ^ 2 := mul_nonneg ha2.le (sq_nonneg D)
  constructor <;> nlinarith [hP.1, hP.2]

/-- **The massless line is never slower than half**: `E² ≥ |k|²/4` while `a² |k|² ≤ 1`. -/
theorem photon_floor {a : ℝ} (ha : 0 < a) (k : Fin 3 → ℝ) (hX : a ^ 2 * psq k ≤ 1) (E : ℝ)
    (hE : 0 ≤ E) (hC : Real.cosh (a * E) = poleCosh a 0 k) : psq k / 4 ≤ E ^ 2 := by
  have hP := pole_uniform ha 0 k (by linarith)
  set C := poleCosh a 0 k
  set D := 2 * (C - 1) / a ^ 2 with hD
  have ha2 : 0 < a ^ 2 := by positivity
  have hC1 : 1 ≤ C := hC ▸ Real.one_le_cosh (a * E)
  have hC0 : 0 < C := by linarith
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at hP
  rw [abs_le] at hP
  have hq0 : 0 ≤ psq k := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : a ^ 2 * (3 / 8 * psq k ^ 2) ≤ 3 / 8 * psq k := by
    have : a ^ 2 * psq k * psq k ≤ 1 * psq k := mul_le_mul_of_nonneg_right hX hq0
    nlinarith
  have hDl : 5 / 8 * psq k ≤ D := by linarith [hP.1]
  have hDu : D ≤ 11 / 8 * psq k := by linarith [hP.2]
  have hCm : C = 1 + a ^ 2 * D / 2 := by rw [hD]; first | (field_simp; ring) | field_simp
  have hC2 : C ≤ 2 := by
    rw [hCm]
    have : a ^ 2 * D ≤ a ^ 2 * (11 / 8 * psq k) := mul_le_mul_of_nonneg_left hDu ha2.le
    nlinarith
  obtain ⟨_, hl⟩ := cosh_energy ha hE hC
  have hDC : D / 2 ≤ D / C := div_le_div_of_nonneg_left (by linarith) hC0 hC2
  linarith

end PMAction.D4Dispersion
