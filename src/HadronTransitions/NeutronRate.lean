import E8Transitions.PulledWave
import HadronTransitions.NeutronContinuum

/-!
# The rate of the neutron from the pulse

`OpenChannel` has the neutron with its way out to `p e ν̄` in the update, and no held state. This module has the time it takes.

**The products.** The proton is so heavy that it stands. Then a product has two numbers: `w`, the bill of the electron, and `k`, that of the neutrino. Its bill is `M + w + k` (`bill`). The neutrino has the weight `k² dk`. The electron has a weight that can be chosen (`Weighing`), and the angles are in the size of the coupling.

| | Weight of the electron | Phase integral |
| --- | --- | --- |
| Free (`free`) | `p² dp = √(w² − 1) w dw` | `phaseFactor` of `NeutronContinuum` |
| Pulled by the proton (`pulled`) | the same times the height of its wave at the proton (`pulled_is`) | `pulledFactor` |

**The law** (`decays_by`). Start with the neutron. For the coupling `f` and the time `τ/f²`, the part that is left goes to `exp(−2π F τ)` as `f` goes to zero. `F` is the sum over the products with the bill of the neutron (`dense`, `at_bill`): the phase integral. It holds for the free electron (`neutron_decays`) and for the pulled one (`pulled_decays`). So the exponential law and the phase integral both come from one pulse that loses nothing. `neutron_goes`: at the end nothing is left.

**The pull.** The way out is at the proton, so a wave that is higher there gives a faster way out. `E8Transitions.PulledWave.wave` proves how much: `2πη/(1 − exp(−2πη))`, with `η = α w/p`. **This is the Fermi factor of `NeutronContinuum`, and it is no supplied number any more.** The neutron lives less than `881.68 s` with it (`pulled_seconds`), and `911 s` without.

**The same rate** (`same_rate`). With the square of the coupling `f² = G_F² q²|V_ud|² (1 + Δ_R^V)(1 + 3 g_A²) · 16π²/(2π)⁶` this is the rate of `NeutronContinuum`. `16π²` are the two angles, and `(2π)⁶` is the count of two momenta. **So `2π³` in that formula is no input any more**: it is `(2π)⁶/(2π · 16π²)`.

**Put in.** The strength, as it is in `NeutronContinuum` (`G_F`, `V_ud`, `Δ_R^V` and `g_A`). That the pulled waves are the products, each with its own bill, and that all waves with a turn around the proton are zero there. The proton is a point and does not recoil. Bills go up to `A` for the electron and `B` for the neutrino, and nothing depends on them, if the neutron can reach neither. The spins are summed in the strength. The electron that stays with the proton as an atom is left out.

**By number** (`tools/neutron_law.py`): the pulse goes to this law as the coupling goes down.

**Limits.** It is the limit of a weak coupling. The light that goes off is not here. No certified value changes.
-/

noncomputable section
namespace HadronTransitions.NeutronRate
open Filter Topology MeasureTheory E8Transitions.OutForGood E8Transitions.InSpace E8Transitions.OpenOrClosed E8Transitions.HowFast E8Transitions.PulledWave HadronConstants NeutronContinuum

/-- How the electrons are weighed by their bill `w`: a continuous weight that is not below zero. -/
structure Weighing where
  at_ : ℝ → ℝ
  smooth : Continuous at_
  low : ∀ w, 1 ≤ w → 0 ≤ at_ w

attribute [fun_prop] Weighing.smooth

/-- A free electron: `p² dp = √(w² − 1) w dw`. -/
def free : Weighing := ⟨fun w => √(w ^ 2 - 1) * w, by fun_prop, fun w hw => mul_nonneg (Real.sqrt_nonneg _) (by linarith)⟩

/-- The weight of the neutrino with the bill `k`, up to `B`. -/
def neutrino (B k : ℝ) : ℝ := (Set.Icc 0 B).indicator (fun k => k ^ 2) k

section products
variable (S : Weighing) (M A B : ℝ)

/-- The bill of the products: the proton at rest, the electron and the neutrino. -/
def bill : C(Band 1 A × Band 0 B, ℝ) := ⟨fun z => M + z.1 + z.2, by fun_prop⟩

/-- The way out, at each product. -/
def way : C(Band 1 A × Band 0 B, ℂ) := ⟨fun z => ((√(S.at_ z.1) * z.2 : ℝ) : ℂ), by have := S.smooth; fun_prop⟩

/-- All products. -/
abbrev Products : Measure (Band 1 A × Band 0 B) := (evenly 1 A).prod (evenly 0 B)

/-- The density of the products by how much their bill is above that of the neutron. -/
def density (E₀ x : ℝ) : ℝ := ∫ w in Set.Icc 1 A, S.at_ w * neutrino B (x + E₀ - w)
end products

section facts
variable (S : Weighing) {A B E₀ : ℝ}

theorem neutrino_nonneg (B k : ℝ) : 0 ≤ neutrino B k := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem neutrino_measurable (B : ℝ) : Measurable (neutrino B) := (by fun_prop : Measurable fun k : ℝ => k ^ 2).indicator measurableSet_Icc

theorem neutrino_low {k : ℝ} (hk : k ≤ B) : neutrino B k = max k 0 ^ 2 := by
  rcases le_total 0 k with h | h
  · have m : k ∈ Set.Icc 0 B := ⟨h, hk⟩
    rw [neutrino, Set.indicator_of_mem m, max_eq_left h]
  · rw [max_eq_right h]
    rcases h.eq_or_lt with h' | h'
    · subst h'; by_cases b : (0 : ℝ) ∈ Set.Icc 0 B
      · rw [neutrino, Set.indicator_of_mem b]
      · rw [neutrino, Set.indicator_of_notMem b]; simp
    · rw [neutrino, Set.indicator_of_notMem fun m : k ∈ Set.Icc 0 B => absurd m.1 (not_le.2 h')]; simp

/-- Both weights together have a finite sum. -/
theorem sums (A B E₀ : ℝ) : Integrable (fun z : ℝ × ℝ => S.at_ z.1 * neutrino B (z.2 + E₀ - z.1)) ((volume.restrict (Set.Icc 1 A)).prod volume) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := A)).exists_bound_of_continuousOn S.smooth.continuousOn
  have dom : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * (Set.Icc (1 - E₀) (A - E₀ + B)).indicator (fun _ => C * B ^ 2) z.2) ((volume.restrict (Set.Icc 1 A)).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
  refine dom.mono' (((S.smooth.measurable.comp measurable_fst).mul ((neutrino_measurable B).comp (by fun_prop))).aestronglyMeasurable) ?_
  have mem : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Set.Icc 1 A)).prod volume), z.1 ∈ Set.Icc 1 A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [mem] with z hz
  rw [one_mul, norm_mul, Real.norm_of_nonneg (neutrino_nonneg _ _)]
  have c0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hz)
  by_cases h : z.2 + E₀ - z.1 ∈ Set.Icc 0 B
  · have m : z.2 ∈ Set.Icc (1 - E₀) (A - E₀ + B) := ⟨by linarith [h.1, hz.1], by linarith [h.2, hz.2]⟩
    rw [Set.indicator_of_mem m, neutrino, Set.indicator_of_mem h]
    exact mul_le_mul (hC _ hz) (pow_le_pow_left₀ h.1 h.2 2) (sq_nonneg _) c0
  · rw [neutrino, Set.indicator_of_notMem h, mul_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem density_sums (A B E₀ : ℝ) : Integrable (density S A B E₀) := (sums S A B E₀).integral_prod_right

/-- **It is the density of the products.** -/
theorem dense (M A B ε : ℝ) (r : ℝ) : ∫ y, ((‖way S A B y‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(((bill M A B y - ε : ℝ) : ℂ) * r) * Complex.I) ∂(Products A B) = ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (density S A B (ε - M) x : ℂ) := by
  let P : ℝ → ℂ := fun x => Complex.exp (-(x * r) * Complex.I)
  have P1 : ∀ x, ‖P x‖ = 1 := fun x => by
    simp only [P]; rw [show -((x : ℂ) * r) * Complex.I = ((-(x * r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have cP : Continuous P := by fun_prop
  have cS := S.smooth
  let c : C(Band 1 A × Band 0 B, ℂ) := ⟨fun y => ((‖way S A B y‖ ^ 2 : ℝ) : ℂ) * P (bill M A B y - ε), by fun_prop⟩
  have ic : Integrable c (Products A B) := by
    obtain ⟨m, hm⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuous.continuousOn
    exact Integrable.of_bound c.continuous.aestronglyMeasurable m (.of_forall fun y => hm y trivial)
  change ∫ y, c y ∂(Products A B) = _
  rw [Products, integral_prod _ ic]
  -- the neutrino first
  have inner : ∀ w : Band 1 A, ∫ k, c (w, k) ∂(evenly 0 B) = ∫ x : ℝ, P x * ((S.at_ w * neutrino B (x + (ε - M) - w) : ℝ) : ℂ) := fun w => by
    have s : ∫ k, c (w, k) ∂(evenly 0 B) = ∫ k : Band 0 B, (fun k : ℝ => ((S.at_ w * k ^ 2 : ℝ) : ℂ) * P (M + w + k - ε)) k ∂(evenly 0 B) := by
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      simp only [c, way, bill, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, Real.sq_sqrt (S.low _ w.2.1)]
    rw [s, evenly, integral_subtype_comap measurableSet_Icc (fun k : ℝ => ((S.at_ w * k ^ 2 : ℝ) : ℂ) * P (M + w + k - ε)), ← integral_indicator measurableSet_Icc,
      ← integral_add_right_eq_self (fun k : ℝ => (Set.Icc 0 B).indicator (fun k : ℝ => ((S.at_ w * k ^ 2 : ℝ) : ℂ) * P (M + w + k - ε)) k) ((ε - M) - w)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : x + ((ε - M) - w) = x + (ε - M) - w := by ring
    simp only [e]
    by_cases h : x + (ε - M) - (w : ℝ) ∈ Set.Icc 0 B
    · rw [Set.indicator_of_mem h, neutrino, Set.indicator_of_mem h, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem h, neutrino, Set.indicator_of_notMem h]; simp
  simp only [inner]
  rw [evenly, integral_subtype_comap measurableSet_Icc (fun w : ℝ => ∫ x : ℝ, P x * ((S.at_ w * neutrino B (x + (ε - M) - w) : ℝ) : ℂ))]
  have int : Integrable (Function.uncurry fun w x : ℝ => P x * ((S.at_ w * neutrino B (x + (ε - M) - w) : ℝ) : ℂ)) ((volume.restrict (Set.Icc 1 A)).prod volume) :=
    ((sums S A B (ε - M)).ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (cP.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => (P1 z.2).le)
  rw [integral_integral_swap int]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ∫ w in Set.Icc 1 A, P x * ((S.at_ w * neutrino B (x + (ε - M) - w) : ℝ) : ℂ) = P x * (density S A B (ε - M) x : ℂ)
  rw [integral_const_mul, integral_complex_ofReal]; rfl

/-- **At the bill of the neutron**: the neutrino has what the electron leaves. -/
theorem at_bill (h1 : 1 ≤ E₀) (hA : E₀ ≤ A) (hB : E₀ - 1 ≤ B) : density S A B E₀ 0 = ∫ w in (1 : ℝ)..E₀, S.at_ w * (E₀ - w) ^ 2 := by
  have cS := S.smooth
  have h : density S A B E₀ 0 = ∫ w in (1 : ℝ)..A, S.at_ w * max (E₀ - w) 0 ^ 2 := by
    rw [intervalIntegral.integral_of_le (h1.trans hA), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    rw [zero_add, neutrino_low (by linarith [hw.1])]
  have ii : ∀ a b, IntervalIntegrable (fun w => S.at_ w * max (E₀ - w) 0 ^ 2) volume a b := fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals (ii 1 E₀) (ii E₀ A)]
  have z : ∫ w in E₀..A, S.at_ w * max (E₀ - w) 0 ^ 2 = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hA] at hw
    change S.at_ w * max (E₀ - w) 0 ^ 2 = 0
    rw [max_eq_right (sub_nonpos.2 hw.1)]; ring
  rw [z, add_zero]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_of_le h1] at hw
  simp only [max_eq_left (sub_nonneg.2 hw.2)]

/-- It is smooth enough there. -/
theorem density_smooth (hB : E₀ - 1 < B) (h1 : 1 ≤ E₀) (x : ℝ) (hx : |x| ≤ B - (E₀ - 1)) : |density S A B E₀ x - density S A B E₀ 0| ≤ (∫ w in Set.Icc 1 A, S.at_ w * (2 * B)) * |x| := by
  have cS := S.smooth
  have B0 : 0 < B := by linarith
  have x1 := (abs_le.1 hx).2
  have low : ∀ {y : ℝ}, y ≤ B - (E₀ - 1) → ∀ w ∈ Set.Icc 1 A, S.at_ w * neutrino B (y + E₀ - w) = S.at_ w * max (y + E₀ - w) 0 ^ 2 := fun hy w hw => by rw [neutrino_low (by linarith [hw.1])]
  have i : ∀ y : ℝ, Integrable (fun w => S.at_ w * max (y + E₀ - w) 0 ^ 2) (volume.restrict (Set.Icc 1 A)) := fun y => (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have j : Integrable (fun w => S.at_ w * (2 * B)) (volume.restrict (Set.Icc 1 A)) := (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  rw [density, density, setIntegral_congr_fun measurableSet_Icc (low x1), setIntegral_congr_fun measurableSet_Icc (low (y := 0) (by linarith)), ← integral_sub (i x) (i 0), ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (j.mul_const _) ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun w hw => ?_))
  have a0 : 0 ≤ max (x + E₀ - w) 0 := le_max_right _ _
  have b0 : 0 ≤ max (0 + E₀ - w) 0 := le_max_right _ _
  have a1 : max (x + E₀ - w) 0 ≤ B := max_le (by linarith [hw.1]) B0.le
  have b1 : max (0 + E₀ - w) 0 ≤ B := max_le (by linarith [hw.1]) B0.le
  have d : |max (x + E₀ - w) 0 - max (0 + E₀ - w) 0| ≤ |x| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (S.low _ hw.1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (S.low _ hw.1)
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg a0 b0)]
  exact mul_le_mul (by linarith) d (abs_nonneg _) (by linarith)
end facts

/-! ## The pull of the proton -/

theorem alpha_low : 0 < E8Constants.Values.alpha := by linarith [E8Constants.Values.alpha_bounds.1]

theorem glue_less (x : ℝ) : expNegInvGlue x < 1 := by
  rw [expNegInvGlue]; split_ifs with h
  · exact one_pos
  · exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 (not_le.1 h)))

/-- **A pulled electron.** The way out is at the proton, and there the wave of the electron is higher (`E8Transitions.PulledWave.wave`), with the pull `η = α w/p`. The form here has no step at the electron at rest. -/
def pulled : Weighing where
  at_ w := 2 * Real.pi * E8Constants.Values.alpha * max w 1 ^ 2 / (1 - expNegInvGlue (√(w ^ 2 - 1) / (2 * Real.pi * E8Constants.Values.alpha * max w 1)))
  smooth := by
    have a := alpha_low
    have g : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    have m : ∀ w : ℝ, 0 < max w 1 := fun w => lt_max_of_lt_right one_pos
    refine Continuous.div (by fun_prop) (continuous_const.sub (g.comp (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_))) fun w => ?_
    · have := m w; have := Real.pi_pos; positivity
    · exact (sub_pos.2 (glue_less _)).ne'
  low w _ := by
    have := alpha_low; have := Real.pi_pos
    exact div_nonneg (by positivity) (sub_pos.2 (glue_less _)).le

/-- **It is the free electron times the height of the pulled wave at the proton.** -/
theorem pulled_is {w : ℝ} (hw : 1 < w) : pulled.at_ w = free.at_ w * height (E8Constants.Values.alpha * w / √(w ^ 2 - 1)) := by
  have a := alpha_low
  have p0 : 0 < √(w ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  have pi := Real.pi_pos
  have w0 : 0 < w := by linarith
  have x0 : 0 < √(w ^ 2 - 1) / (2 * Real.pi * E8Constants.Values.alpha * w) := by positivity
  have e : -(√(w ^ 2 - 1) / (2 * Real.pi * E8Constants.Values.alpha * w))⁻¹ = -(2 * Real.pi * (E8Constants.Values.alpha * w / √(w ^ 2 - 1))) := by field_simp
  have l : Real.exp (-(2 * Real.pi * (E8Constants.Values.alpha * w / √(w ^ 2 - 1)))) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  simp only [pulled, free, height, max_eq_left hw.le]
  rw [expNegInvGlue, ite_eq_right (not_le.2 x0), e]
  have := (sub_pos.2 l).ne'
  field_simp

/-- The phase integral with the pull. -/
def pulledFactor (E₀ : ℝ) : ℝ := ∫ w in (1 : ℝ)..E₀, √(w ^ 2 - 1) * w * height (E8Constants.Values.alpha * w / √(w ^ 2 - 1)) * (E₀ - w) ^ 2

theorem pulled_at {E₀ : ℝ} (h : 1 ≤ E₀) : ∫ w in (1 : ℝ)..E₀, pulled.at_ w * (E₀ - w) ^ 2 = pulledFactor E₀ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with w h1 hw
  rw [Set.uIoc_of_le h] at hw; rw [pulled_is hw.1]; rfl

/-! ## The neutron -/

/-- The part of the neutron that is left after the time `t`, for the coupling `f`. -/
def stays (S : Weighing) (A B f t : ℝ) : ℝ :=
  ‖inner ℂ (light : World (Products A B)) (turn (total (Products A B) CompositeMasses.neutron (bill CompositeMasses.proton A B) ((f : ℂ) • way S A B)) t (light : World (Products A B)))‖ ^ 2

section neutron
variable {A B : ℝ} (hA : neutronCutoffExact ≤ A) (hB : neutronCutoffExact - 1 < B)
include hA hB

/-- **The neutron decays by an exponential law**, for each weighing of the electron. The rate is the sum over the products with its bill. -/
theorem decays_by (S : Weighing) {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun f : ℝ => stays S A B f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * ∫ w in (1 : ℝ)..neutronCutoffExact, S.at_ w * (neutronCutoffExact - w) ^ 2) * τ))) := by
  rw [← at_bill S (by linarith [cutoff_bounds.1]) hA hB.le]
  exact decays CompositeMasses.neutron _ _ (density_sums S A B neutronCutoffExact) (fun r => dense S _ A B _ r) (sub_pos.2 hB) (density_smooth S hB (by linarith [cutoff_bounds.1])) hτ

/-- **With a free electron the rate is the phase integral.** -/
theorem neutron_decays {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun f : ℝ => stays free A B f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * neutronPhaseSpace) * τ))) := by
  rw [neutronPhaseSpace_eq_integral]; exact decays_by hA hB free hτ

/-- **With the pull of the proton it is the phase integral with the height of the wave.** -/
theorem pulled_decays {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun f : ℝ => stays pulled A B f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * pulledFactor neutronCutoffExact) * τ))) := by
  rw [← pulled_at (by linarith [cutoff_bounds.1])]; exact decays_by hA hB pulled hτ

/-- **At the end nothing is left of it.** -/
theorem neutron_goes {η : ℝ} (hη : 0 < η) : ∃ τ, 0 ≤ τ ∧ ∀ᶠ f : ℝ in 𝓝[≠] 0, stays free A B f (τ / f ^ 2) < η :=
  all_goes CompositeMasses.neutron _ _ (density_sums free A B neutronCutoffExact) (fun r => dense free _ A B _ r) (sub_pos.2 hB) (density_smooth free hB (by linarith [cutoff_bounds.1]))
    (by
      have e : density free A B neutronCutoffExact 0 = neutronPhaseSpace := by rw [at_bill free (by linarith [cutoff_bounds.1]) hA hB.le, neutronPhaseSpace_eq_integral]; rfl
      rw [e]; linarith [neutronPhaseSpace_bounds.1]) hη
end neutron

/-- The square of the coupling: the strength of `NeutronContinuum`, two angles, and the count of two momenta. -/
def strength : ℝ := (E8Constants.Values.fermi 1) ^ 2 * neutronNorm * axialFactor * ((4 * Real.pi) ^ 2 / (2 * Real.pi) ^ 6)

/-- **It is the rate of `NeutronContinuum`**, for each phase integral `F`: the time `τ/f²` for `2π F τ = 1` is its lifetime. -/
theorem same_rate {F : ℝ} (hF : F ≠ 0) : neutronContinuumSeconds F = ParticleAction.PhysicalUnits.electronTime * (1 / (2 * Real.pi * F) / strength) := by
  have hG : (E8Constants.Values.fermi 1) ≠ 0 := ParticleAction.Values.fermiME_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hN : neutronNorm ≠ 0 := by linarith [neutronNorm_bounds.1]
  have hA : axialFactor ≠ 0 := by linarith [axialFactor_bounds.1]
  rw [neutronContinuum_rate _ hF, strength, ← axialFactor]
  field_simp
  norm_num

/-! ## What the pull does to the time -/

/-- The height is at least its first two terms. -/
theorem height_low {η : ℝ} (hη : 0 < η) : 1 + Real.pi * η ≤ height η := by
  set x := 2 * Real.pi * η with hx
  have x0 : 0 < x := by have := Real.pi_pos; positivity
  have up : MonotoneOn (fun y : ℝ => 2 + y - (2 - y) * Real.exp y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    have d : HasDerivAt (fun y : ℝ => 2 + y - (2 - y) * Real.exp y) (1 - ((-1) * Real.exp y + (2 - y) * Real.exp y)) y :=
      ((hasDerivAt_id y).const_add 2).sub (((hasDerivAt_id y).const_sub 2).mul (Real.hasDerivAt_exp y))
    rw [d.deriv]
    have a := Real.add_one_le_exp (-y)
    have b : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  have g := up (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 x0.le) x0.le
  simp only [add_zero, sub_zero, Real.exp_zero, mul_one, sub_self] at g
  have l : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have b : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [height, ← hx, le_div_iff₀ (by linarith)]
  have h : 2 - x ≤ (2 + x) * Real.exp (-x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 - x) * Real.exp x ≤ 2 + x) (Real.exp_pos (-x)).le
    rw [mul_assoc, mul_comm (Real.exp x), b, mul_one] at this; exact this
  have e : Real.pi * η = x / 2 := by rw [hx]; ring
  rw [e]; linarith

/-- The pull makes the phase integral larger, by at least its first term. -/
theorem pulled_more : neutronPhaseSpace + Real.pi * E8Constants.Values.alpha * neutronCoulombLinear ≤ pulledFactor neutronCutoffExact := by
  have E1 : 1 ≤ neutronCutoffExact := by linarith [cutoff_bounds.1]
  have a0 := alpha_low
  rw [← pulled_at E1, neutronPhaseSpace_eq_integral, neutronCoulombLinear, ← coulomb_linear_integral, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have cS := pulled.smooth
  refine intervalIntegral.integral_mono_on_of_le_Ioo E1 (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun w hw => ?_
  have p0 : 0 < √(w ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith [hw.1])
  have w0 : 0 < w := by linarith [hw.1]
  rw [pulled_is hw.1]
  have h := height_low (η := E8Constants.Values.alpha * w / √(w ^ 2 - 1)) (by positivity)
  have k := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg p0.le w0.le) (sq_nonneg (neutronCutoffExact - w)))
  calc _ = √(w ^ 2 - 1) * w * (neutronCutoffExact - w) ^ 2 * (1 + Real.pi * (E8Constants.Values.alpha * w / √(w ^ 2 - 1))) := by field_simp
    _ ≤ _ := k
    _ = _ := by simp only [free]; ring

/-- **With the pull the neutron lives less than `881.68` seconds.** Without it `NeutronContinuum` has `911`. The light that goes off is not in this. -/
theorem pulled_seconds : neutronContinuumSeconds (pulledFactor neutronCutoffExact) < 881.68 := by
  refine lt_of_le_of_lt ?_ neutronLifetimeContinuumCoulombSeconds_bounds.2
  have a0 := alpha_low
  have pi := Real.pi_pos
  have c0 := neutronCoulombLinear_bounds.1
  have b0 := neutronPhaseSpace_bounds.1
  have pos : 0 < neutronPhaseSpace + Real.pi * E8Constants.Values.alpha * neutronCoulombLinear := by
    have : 0 < neutronCoulombLinear := by linarith
    have : 0 < neutronPhaseSpace := by linarith
    positivity
  have st : 0 < strength := by
    have := ParticleAction.Values.fermiME_pos
    have : 0 < neutronNorm := by linarith [neutronNorm_bounds.1]
    have : 0 < axialFactor := by linarith [axialFactor_bounds.1]
    unfold strength; positivity
  rw [neutronLifetimeContinuumCoulombSeconds, same_rate (pos.trans_le pulled_more).ne', same_rate pos.ne']
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left pulled_more (by positivity))) st.le) ParticleAction.PhysicalUnits.electronTime_pos.le

end HadronTransitions.NeutronRate
