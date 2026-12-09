import PMAction.D4Dispersion
import PMAction.StateCounting

/-!
# Real emission on the substrate (bridge task B4 (i), the emission numerators)

On the torus the external momenta are exact labels (`StateCounting`: the coordinate torus's
spatial labels). The substrate changes only how energy is read from them: every line's energy is
the pole of the D₄ symbol in the time direction (`D4Dispersion`), the same symbol the loops use.
So a real-emission rate on the substrate is the continuum's integrand `R` evaluated at the
substrate's energies, summed over the torus modes.

* `root_close`: an energy is the root of its square, `|x − y| ≤ e / y` when `|x² − y²| ≤ e`.
* `energy_uniform`: a line of mass `m` (`m = 0` for the photon, with a cut `|k| ≥ ν`) has energy
  within `a² (B + D²/2)/ν` of `√(|k|² + m²)`, `B = 3/8 |k|⁴ + 1/4 |k|² m²`
  (`D4Dispersion.energy_sq_uniform`). Uniform on a bounded region.
* `substrate_rate_tendsto`: if the energy readings are within `η n → 0` of the continuum's on the
  region and the continuum integrand is Lipschitz in them there, the substrate's mode sum tends to
  the continuum integral (`StateCounting.phaseSpace_uniform`). With `η n` from `energy_uniform` at
  spacing `a n → 0`, this is the joint limit away from the soft region.

The Lipschitz constant is a property of the continuum integrand on the region, which is
mathematics: away from zero photon momentum every denominator of the tree amplitude (`p·k ≥
|k|(E − |p|) > 0` for a massive line) is bounded below on a bounded region. The soft region is
B4 (ii).
-/

noncomputable section
namespace PMAction.RealEmission
open Filter Topology PMAction.SpatialContinuum

/-- **An energy is the root of its square.** -/
lemma root_close {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : |x ^ 2 - y ^ 2| ≤ e) :
    |x - y| ≤ e / y := by
  rw [le_div_iff₀ hy]
  have h1 : |x - y| * y ≤ |x - y| * (x + y) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |x - y| * (x + y) = |x ^ 2 - y ^ 2| := by
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
      abs_of_pos (by linarith : 0 < x + y)]
  linarith

/-- **A line's energy on the substrate is uniformly the continuum's.** The energy is the pole of
the D₄ symbol (`D4Dispersion`); `ν > 0` is a floor for `√(|k|² + m²)` on the region (the mass, or a
photon cut). -/
theorem energy_uniform {a : ℝ} (ha : 0 < a) (m : ℝ) (k : Fin 3 → ℝ) (hX : a ^ 2 * psq k ≤ 2)
    {ν : ℝ} (hν : 0 < ν) (hνk : ν ≤ Real.sqrt (psq k + m ^ 2)) (E : ℝ) (hE : 0 ≤ E)
    (hC : Real.cosh (a * E) = D4Dispersion.poleCosh a m k) :
    |E - Real.sqrt (psq k + m ^ 2)| ≤ a ^ 2 * ((3 / 8 * psq k ^ 2 + 1 / 4 * psq k * m ^ 2) +
      (2 * (D4Dispersion.poleCosh a m k - 1) / a ^ 2) ^ 2 / 2) / ν := by
  have hq0 : 0 ≤ psq k := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hy0 : 0 < Real.sqrt (psq k + m ^ 2) := hν.trans_le hνk
  have hsq : |E ^ 2 - Real.sqrt (psq k + m ^ 2) ^ 2| ≤ a ^ 2 * ((3 / 8 * psq k ^ 2 +
      1 / 4 * psq k * m ^ 2) + (2 * (D4Dispersion.poleCosh a m k - 1) / a ^ 2) ^ 2 / 2) := by
    rw [Real.sq_sqrt (by positivity)]
    exact D4Dispersion.energy_sq_uniform ha m k hX E hE hC
  refine (root_close hE hy0 hsq).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hν hνk

open MeasureTheory in
open scoped Pointwise in
/-- **The substrate's rate tends to the continuum's** away from the soft region. The integrand is
the continuum's `R` at the substrate's readings `Φ n x` (energies on the torus `n`, spacing tied
to it); the readings are within `η n → 0` of the continuum's `Φ0 x` on the region, and `R` is
`K`-Lipschitz in them there. -/
theorem substrate_rate_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ] (R : (κ → ℝ) → ℝ)
    (Φ : ℕ → (ι → ℝ) → κ → ℝ) (Φ0 : (ι → ℝ) → κ → ℝ) (hF : Continuous fun x => R (Φ0 x))
    {s : Set (ι → ℝ)} (hs₁ : Bornology.IsBounded s) (hs₂ : MeasurableSet s)
    (hs₃ : volume (frontier s) = 0) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ s, ∀ y : κ → ℝ, |R y - R (Φ0 x)| ≤ K * ∑ j, |y j - Φ0 x j|)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hΦ : ∀ n, ∀ x ∈ s, ∀ j, |Φ n x j - Φ0 x j| ≤ η n) :
    Tendsto (fun n : ℕ => (∑' x : ↑(s ∩ (n : ℝ)⁻¹ • Submodule.span ℤ
        (Set.range (Pi.basisFun ℝ ι))), R (Φ n x)) / (n : ℝ) ^ Fintype.card ι /
          (2 * Real.pi) ^ Fintype.card ι)
      atTop (𝓝 ((∫ x in s, R (Φ0 x)) / (2 * Real.pi) ^ Fintype.card ι)) := by
  have hlim : Tendsto (fun n => K * ((Fintype.card κ : ℝ) * η n)) atTop (𝓝 0) := by
    have h := (hη.const_mul (Fintype.card κ : ℝ)).const_mul K
    rwa [mul_zero, mul_zero] at h
  refine StateCounting.phaseSpace_uniform hF hs₁ hs₂ hs₃ (fun n x => R (Φ n x))
    (fun n => K * ((Fintype.card κ : ℝ) * η n)) hlim fun n x hx => ?_
  refine (hLip x hx _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc ∑ j, |Φ n x j - Φ0 x j| ≤ ∑ _j : κ, η n := Finset.sum_le_sum fun j _ => hΦ n x hx j
    _ = (Fintype.card κ : ℝ) * η n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PMAction.RealEmission
