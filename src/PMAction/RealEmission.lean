import PMAction.SpatialContinuum
import PMAction.StateCounting

/-!
# Real emission on the substrate (bridge task B4 (i), the emission numerators)

On the torus the external momenta are exact labels (`StateCounting`: `p = c/n`); the substrate
changes only how energy is read from them. So a real-emission rate on the substrate is the
continuum's integrand `R` evaluated at the substrate's energy readings, summed over the torus modes.

* `kin`: the substrate's squared momentum at continuum momentum `p` and spacing `a`,
  `Σ sin²(a pⱼ)/a²` (`DomainWallSpectrum.kineticNorm`). A record of mass `m` has energy
  `√(kin + m²)` (`MovingRecord.lightEnergy` with the sine momentum).
* `kin_uniform`: for `|pⱼ| ≤ R` and `a R ≤ 1`, `|kin a p − |p|²| ≤ (9/4) R⁴ a²`. The bound is uniform
  on the region.
* `light_uniform`: the light branch (the massless line, `SpatialContinuum.light_continuum`) reads
  `E²/a²` within `8 R⁴ a²` of `|p|²` on the same region.
* `root_close`: an energy is the root of its square, `|x − y| ≤ e / y` when `|x² − y²| ≤ e`.
* `massive_energy_uniform`, `light_energy_uniform`: the energies themselves, within
  `(9/4) R⁴ a² / m` (mass `m`) and `8 R⁴ a² / δ` (massless, `|p| ≥ δ`).
* `substrate_rate_tendsto`: if the energy readings are within `η n → 0` of the continuum's on the
  region and the continuum integrand is Lipschitz in them there, the substrate's mode sum tends to
  the continuum integral (`StateCounting.phaseSpace_uniform`). With `η n` from the bounds above at
  spacing `a n → 0`, this is the joint limit away from the soft region.

The Lipschitz constant is a property of the continuum integrand on the region, which is
mathematics: away from zero photon momentum every denominator of the tree amplitude (`p·k ≥
|k|(E − |p|) > 0` for a massive line) is bounded below on a bounded region. The soft region is
B4 (ii).
-/

noncomputable section
namespace PMAction.RealEmission
open Filter Topology PMAction.SpatialContinuum PMAction.DomainWallSpectrum

/-- The substrate's squared momentum at continuum momentum `p`, spacing `a`. -/
def kin (a : ℝ) (p : Fin 3 → ℝ) : ℝ := kineticNorm (fun j => a * p j) / a ^ 2

lemma sq_le_of_abs {x R : ℝ} (h : |x| ≤ R) : x ^ 2 ≤ R ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma psq_le {R : ℝ} (p : Fin 3 → ℝ) (hp : ∀ j, |p j| ≤ R) : psq p ≤ 3 * R ^ 2 := by
  unfold psq
  calc ∑ j, p j ^ 2 ≤ ∑ _j : Fin 3, R ^ 2 := Finset.sum_le_sum fun j _ => sq_le_of_abs (hp j)
    _ = 3 * R ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

lemma pow4_sum_le {R : ℝ} (p : Fin 3 → ℝ) (hp : ∀ j, |p j| ≤ R) : ∑ j, p j ^ 4 ≤ 3 * R ^ 4 := by
  have h : ∀ j, p j ^ 4 ≤ R ^ 4 := fun j => by
    have h2 := sq_le_of_abs (hp j)
    have := pow_le_pow_left₀ (sq_nonneg (p j)) h2 2
    calc p j ^ 4 = (p j ^ 2) ^ 2 := by ring
      _ ≤ (R ^ 2) ^ 2 := this
      _ = R ^ 4 := by ring
  calc ∑ j, p j ^ 4 ≤ ∑ _j : Fin 3, R ^ 4 := Finset.sum_le_sum fun j _ => h j
    _ = 3 * R ^ 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

lemma small_of {R a : ℝ} (ha : 0 < a) (haR : a * R ≤ 1) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j| ≤ R) (j : Fin 3) : |a * p j| ≤ 1 := by
  rw [abs_mul, abs_of_pos ha]
  have := mul_le_mul_of_nonneg_left (hp j) ha.le
  linarith

/-- **The substrate's squared momentum is uniformly close to `|p|²`.** -/
theorem kin_uniform {R a : ℝ} (ha : 0 < a) (haR : a * R ≤ 1) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j| ≤ R) : |kin a p - psq p| ≤ 9 / 4 * R ^ 4 * a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hkin : |kineticNorm (fun j => a * p j) - a ^ 2 * psq p| ≤
      3 / 4 * a ^ 4 * ∑ j, p j ^ 4 := by
    unfold kineticNorm psq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have := sin_sq_close (a * p j) (small_of ha haR p hp j)
    calc |Real.sin (a * p j) ^ 2 - a ^ 2 * p j ^ 2|
        = |Real.sin (a * p j) ^ 2 - (a * p j) ^ 2| := by ring_nf
      _ ≤ 3 / 4 * (a * p j) ^ 4 := this
      _ = 3 / 4 * a ^ 4 * p j ^ 4 := by ring
  have h4 := pow4_sum_le p hp
  have e : kin a p - psq p = (kineticNorm (fun j => a * p j) - a ^ 2 * psq p) / a ^ 2 := by
    unfold kin
    rw [sub_div, mul_div_cancel_left₀ _ ha2.ne']
  rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
  have : 3 / 4 * a ^ 4 * ∑ j, p j ^ 4 ≤ 3 / 4 * a ^ 4 * (3 * R ^ 4) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

/-- **The light branch is uniformly close to `|p|²`.** -/
theorem light_uniform {R a : ℝ} (ha : 0 < a) (haR : a * R ≤ 1) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j| ≤ R) (E : ℝ) (hlight : E ^ 2 = kineticNorm (fun j => a * p j) +
      (DetuningGap.lightGap (wilson (fun j => a * p j))) ^ 2) :
    |E ^ 2 / a ^ 2 - psq p| ≤ 8 * R ^ 4 * a ^ 2 := by
  have hc := light_continuum p a ha (small_of ha haR p hp) E hlight
  have h4 := pow4_sum_le p hp
  have hR : 0 ≤ R := (abs_nonneg _).trans (hp 0)
  set q := psq p with hqdef
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq : q ≤ 3 * R ^ 2 := psq_le p hp
  have haR0 : 0 ≤ a * R := mul_nonneg ha.le hR
  have haR2 : (a * R) ^ 2 ≤ 1 := by nlinarith
  have haq : a ^ 2 * q ≤ 3 := by
    have := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
    nlinarith
  have haq0 : 0 ≤ a ^ 2 * q := by positivity
  have h1 : (a ^ 2 * q) ^ 2 ≤ 9 := by nlinarith
  have h2 : q ^ 2 ≤ 9 * R ^ 4 := by nlinarith
  have h6 : a ^ 6 * q ^ 4 ≤ 81 * a ^ 2 * R ^ 4 := by
    have e : a ^ 6 * q ^ 4 = a ^ 2 * ((a ^ 2 * q) ^ 2 * q ^ 2) := by ring
    have hp2 : (a ^ 2 * q) ^ 2 * q ^ 2 ≤ 9 * (9 * R ^ 4) :=
      mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    rw [e]
    have := mul_le_mul_of_nonneg_left hp2 (sq_nonneg a)
    linarith
  have h3 : 3 / 4 * a ^ 2 * ∑ j, p j ^ 4 ≤ 3 / 4 * a ^ 2 * (3 * R ^ 4) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have hR4 : 0 ≤ a ^ 2 * R ^ 4 := by positivity
  linarith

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

/-- **A massive record's energy on the substrate is uniformly close to the continuum's.** -/
theorem massive_energy_uniform {R a m : ℝ} (ha : 0 < a) (haR : a * R ≤ 1) (hm : 0 < m)
    (p : Fin 3 → ℝ) (hp : ∀ j, |p j| ≤ R) :
    |Real.sqrt (kin a p + m ^ 2) - Real.sqrt (psq p + m ^ 2)| ≤ 9 / 4 * R ^ 4 * a ^ 2 / m := by
  have hk0 : 0 ≤ kin a p := div_nonneg (kinetic_nonnegative _) (sq_nonneg a)
  have hq0 : 0 ≤ psq p := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hy : m ≤ Real.sqrt (psq p + m ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hy0 : 0 < Real.sqrt (psq p + m ^ 2) := hm.trans_le hy
  have hsq : |Real.sqrt (kin a p + m ^ 2) ^ 2 - Real.sqrt (psq p + m ^ 2) ^ 2| ≤
      9 / 4 * R ^ 4 * a ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show kin a p + m ^ 2 - (psq p + m ^ 2) = kin a p - psq p by ring]
    exact kin_uniform ha haR p hp
  refine (root_close (Real.sqrt_nonneg _) hy0 hsq).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hm hy

/-- **A massless line's energy on the substrate is uniformly close to `|p|`**, for `|p| ≥ δ`. -/
theorem light_energy_uniform {R a δ : ℝ} (ha : 0 < a) (haR : a * R ≤ 1) (hδ : 0 < δ)
    (p : Fin 3 → ℝ) (hp : ∀ j, |p j| ≤ R) (hpδ : δ ≤ Real.sqrt (psq p)) (E : ℝ) (hE : 0 ≤ E)
    (hlight : E ^ 2 = kineticNorm (fun j => a * p j) +
      (DetuningGap.lightGap (wilson (fun j => a * p j))) ^ 2) :
    |E / a - Real.sqrt (psq p)| ≤ 8 * R ^ 4 * a ^ 2 / δ := by
  have hq0 : 0 ≤ psq p := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hy0 : 0 < Real.sqrt (psq p) := hδ.trans_le hpδ
  have hsq : |(E / a) ^ 2 - Real.sqrt (psq p) ^ 2| ≤ 8 * R ^ 4 * a ^ 2 := by
    rw [div_pow, Real.sq_sqrt hq0]
    exact light_uniform ha haR p hp E hlight
  refine (root_close (div_nonneg hE ha.le) hy0 hsq).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hδ hpδ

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
