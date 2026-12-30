import HadronTransitions.NeutronRate
import E8Transitions.SuddenLight

/-!
# The light that goes off when a neutron decays

The electron is not there at first, and then it moves. A charge that starts to move pulls on light (`E8Transitions.SuddenLight`). Here this light is put with the products of `NeutronRate`, in one pulse that loses nothing.

**1. The law** (`decays_light`, `neutron_sheds`). The neutron still goes by an exponential. The rate is the sum over the products with its bill, and now the electron and the light have a part of it. The neutrino gets the rest (`rest`).

**2. Light only takes** (`shed_between`). With light the phase integral is smaller. If no light could go off, the way without it would be whole. If the light had no bill, the ways with it would make up for this in full, since the parts add up to one. So only its bill counts, and the loss has a bound with the mean bill `Σ m ω` in it. **So a great number of waves with a very small bill does nothing**, and no cut is put in for them. This holds to all orders.

**3. To first order** (`first`, `taken`, `outer_term`). Sum over all waves up to the bill `Λ`, with `(2α/π)(artanh β/β − 1) dω/ω` units in each (`SuddenLight.directions`). The loss is `(2α/π)(artanh β/β − 1)(ln(D/Λ) − 3/2)` of what is there, with `D` the bill that the electron leaves. **This is a term of the outer correction that `NeutronContinuum` takes as an input**, up to a number `ln 2Λ` that does not depend on `D`.

**What it is worth** (`tools/neutron_light.py`). The light is a small part. The supplied correction is `+1.505 %` in all.

| Term | Size |
| --- | --- |
| Very short waves, `3 ln(m_p/m_e) − 3/4` | `+2.53 %` |
| The light here, with `ln 2D` | `−0.17 %` |
| The recoil of the electron | `+0.04 %` |
| The other terms of the electron | `−0.89 %` |

**Put in.** The size of the pull on light (`E8Transitions.UnitPull`), with `e² = 4πα`. The proton stands, so it gives no light. The speed of the electron does not change when light goes off, and its bill and that of the light just add. Light that the electron gives can not make a pair.

**Limits.** `Λ` is not derived. A wave with a bill near that of the electron makes it recoil, and this is not here. `shed_between` has any number of waves, and the sum over all of them is taken to first order only. So the light does not give the outer correction, and no certified value changes.
-/

noncomputable section
namespace HadronTransitions.NeutronLight
open Finset Filter Topology MeasureTheory E8Transitions.OutForGood E8Transitions.InSpace E8Transitions.OpenOrClosed E8Transitions.HowFast E8Transitions.SuddenLight HadronConstants NeutronContinuum NeutronRate

/-- What can go off with the products, as a state `y` of `Y`: its part for an electron with the bill `w`, and its own bill. -/
structure Shed (Y : Type*) [TopologicalSpace Y] where
  at_ : ℝ → Y → ℝ
  smooth : Continuous fun z : ℝ × Y => at_ z.1 z.2
  low : ∀ w y, 0 ≤ at_ w y
  cost : Y → ℝ
  even : Continuous cost
  up : ∀ y, 0 ≤ cost y

attribute [fun_prop] Shed.even

section any
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
variable (S : Weighing) (L : Shed Y) (M A B : ℝ)

/-- The electrons that come with the state `y`. -/
def beside (y : Y) : Weighing := ⟨fun w => S.at_ w * L.at_ w y, S.smooth.mul (L.smooth.comp (by fun_prop : Continuous fun w : ℝ => (w, y))), fun w hw => mul_nonneg (S.low w hw) (L.low w y)⟩

/-- The bill of the products with the light. -/
def billL : C(Y × (Band 1 A × Band 0 B), ℝ) := ⟨fun z => L.cost z.1 + bill M A B z.2, by have := L.even; fun_prop⟩

/-- The way out, at each product. -/
def wayL : C(Y × (Band 1 A × Band 0 B), ℂ) := ⟨fun z => way (beside S L z.1) A B z.2, by
  have a := S.smooth
  have b : Continuous fun z : Y × (Band 1 A × Band 0 B) => L.at_ z.2.1 z.1 := L.smooth.comp (by fun_prop : Continuous fun z : Y × (Band 1 A × Band 0 B) => ((z.2.1 : ℝ), z.1))
  simp only [way, beside, ContinuousMap.coe_mk]
  fun_prop⟩

/-- The density of the products by their bill. -/
def densityL (E₀ x : ℝ) : ℝ := ∫ y, density (beside S L y) A B (E₀ - L.cost y) x ∂ν

variable {A B} {E₀ : ℝ}

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem flat : ∃ C, 0 ≤ C ∧ ∀ w ∈ Set.Icc 1 A, ∀ y, (beside S L y).at_ w ≤ C := by
  have c : Continuous fun z : ℝ × Y => S.at_ z.1 * L.at_ z.1 z.2 := (S.smooth.comp continuous_fst).mul L.smooth
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := A)).prod (isCompact_univ (X := Y)) |>.exists_bound_of_continuousOn c.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun w hw y => (le_abs_self _).trans ((hC (w, y) ⟨hw, trivial⟩).trans (le_max_left _ _))⟩

omit [CompactSpace Y] [SecondCountableTopology Y] in
theorem measured (B E₀ : ℝ) : StronglyMeasurable fun z : Y × ℝ => density (beside S L z.1) A B (E₀ - L.cost z.1) z.2 := by
  have c : Continuous fun z : (Y × ℝ) × ℝ => S.at_ z.2 * L.at_ z.2 z.1.1 := (S.smooth.comp continuous_snd).mul (L.smooth.comp (by fun_prop : Continuous fun z : (Y × ℝ) × ℝ => (z.2, z.1.1)))
  have e := L.even
  have g : Continuous fun z : (Y × ℝ) × ℝ => z.1.2 + (E₀ - L.cost z.1.1) - z.2 := by fun_prop
  have m : Measurable fun z : (Y × ℝ) × ℝ => S.at_ z.2 * L.at_ z.2 z.1.1 * neutrino B (z.1.2 + (E₀ - L.cost z.1.1) - z.2) := c.measurable.mul ((neutrino_measurable B).comp g.measurable)
  exact m.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc 1 A))

theorem neutrino_flat (B k : ℝ) : neutrino B k ≤ B ^ 2 := by
  by_cases h : k ∈ Set.Icc 0 B
  · rw [neutrino, Set.indicator_of_mem h]; exact pow_le_pow_left₀ h.1 h.2 2
  · rw [neutrino, Set.indicator_of_notMem h]; positivity

theorem density_flat {C : ℝ} (hC : 0 ≤ C) (T : Weighing) (f : ∀ w ∈ Set.Icc 1 A, T.at_ w ≤ C) (x : ℝ) : ‖density T A B E₀ x‖ ≤ C * B ^ 2 * volume.real (Set.Icc 1 A) :=
  norm_setIntegral_le_of_norm_le_const (by simp) fun w hw => by
    rw [norm_mul, Real.norm_of_nonneg (T.low w hw.1), Real.norm_of_nonneg (neutrino_nonneg _ _)]
    exact mul_le_mul (f w hw) (neutrino_flat _ _) (neutrino_nonneg _ _) hC

theorem density_none (T : Weighing) {x : ℝ} (h : x ∉ Set.Icc (1 - E₀) (A - E₀ + B)) : density T A B E₀ x = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  rw [neutrino, Set.indicator_of_notMem, mul_zero]
  exact fun k => h ⟨by linarith [k.1, hw.1], by linarith [k.2, hw.2]⟩

omit [SecondCountableTopology Y] in
theorem sumsL (A B E₀ : ℝ) : Integrable (fun z : Y × ℝ => density (beside S L z.1) A B (E₀ - L.cost z.1) z.2) (ν.prod volume) := by
  obtain ⟨C, hC, f⟩ := flat (A := A) S L
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn L.even.continuousOn
  have dom : Integrable (fun z : Y × ℝ => (1 : ℝ) * (Set.Icc (1 - E₀) (A - E₀ + B + D)).indicator (fun _ => C * B ^ 2 * volume.real (Set.Icc 1 A)) z.2) (ν.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
  refine dom.mono' (measured S L B E₀).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [one_mul]
  by_cases h : z.2 ∈ Set.Icc (1 - E₀) (A - E₀ + B + D)
  · rw [Set.indicator_of_mem h]; exact density_flat hC _ (fun w hw => f w hw z.1) _
  · rw [Set.indicator_of_notMem h, density_none, norm_zero]
    exact fun k => h ⟨by linarith [k.1, L.up z.1], by linarith [k.2, (le_abs_self _).trans (hD z.1 trivial)]⟩

theorem densityL_sums (A B E₀ : ℝ) : Integrable (densityL ν S L A B E₀) := (sumsL ν S L A B E₀).integral_prod_right

theorem denseL (M A B ε r : ℝ) : ∫ y, ((‖wayL S L A B y‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(((billL L M A B y - ε : ℝ) : ℂ) * r) * Complex.I) ∂(ν.prod (Products A B)) = ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (densityL ν S L A B (ε - M) x : ℂ) := by
  let P : ℝ → ℂ := fun x => Complex.exp (-(x * r) * Complex.I)
  have P1 : ∀ x, ‖P x‖ = 1 := fun x => by
    simp only [P]; rw [show -((x : ℂ) * r) * Complex.I = ((-(x * r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have cP : Continuous P := by fun_prop
  let c : C(Y × (Band 1 A × Band 0 B), ℂ) := ⟨fun y => ((‖wayL S L A B y‖ ^ 2 : ℝ) : ℂ) * P (billL L M A B y - ε), by fun_prop⟩
  have ic : Integrable c (ν.prod (Products A B)) := by
    obtain ⟨m, hm⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuous.continuousOn
    exact Integrable.of_bound c.continuous.aestronglyMeasurable m (.of_forall fun y => hm y trivial)
  change ∫ y, c y ∂(ν.prod (Products A B)) = _
  rw [integral_prod _ ic]
  have inner : ∀ y, ∫ z, c (y, z) ∂(Products A B) = ∫ x : ℝ, P x * (density (beside S L y) A B (ε - M - L.cost y) x : ℂ) := fun y => by
    have d := dense (beside S L y) (M + L.cost y) A B ε r
    rw [show ε - (M + L.cost y) = ε - M - L.cost y by ring] at d
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) d
    have e : billL L M A B (y, z) = bill (M + L.cost y) A B z := by simp only [billL, bill, ContinuousMap.coe_mk]; ring
    simp only [c, ContinuousMap.coe_mk, P, e]; rfl
  simp only [inner]
  have int : Integrable (Function.uncurry fun (y : Y) (x : ℝ) => P x * (density (beside S L y) A B (ε - M - L.cost y) x : ℂ)) (ν.prod volume) :=
    ((sumsL ν S L A B (ε - M)).ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (cP.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => (P1 z.2).le)
  rw [integral_integral_swap int]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [integral_const_mul, integral_complex_ofReal]; rfl

omit [SecondCountableTopology Y] in
theorem densityL_smooth (B0 : 0 < B) : ∃ K, ∀ x, |x| ≤ B - (E₀ - 1) → |densityL ν S L A B E₀ x - densityL ν S L A B E₀ 0| ≤ K * |x| := by
  obtain ⟨C, hC, f⟩ := flat (A := A) S L
  have i : ∀ x, Integrable (fun y => density (beside S L y) A B (E₀ - L.cost y) x) ν := fun x =>
    Integrable.of_bound ((measured S L B E₀).comp_measurable measurable_prodMk_right).aestronglyMeasurable _ (ae_of_all _ fun y => density_flat hC _ (fun w hw => f w hw y) x)
  refine ⟨C * (2 * B) * volume.real (Set.Icc 1 A) * ν.real Set.univ, fun x hx => ?_⟩
  rw [densityL, densityL, ← integral_sub (i x) (i 0), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * (2 * B) * volume.real (Set.Icc 1 A) * |x|) (ae_of_all _ fun y => ?_)).trans_eq (by ring)
  refine (density_smooth (beside S L y) B0 x (by linarith [L.up y])).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have n : ‖∫ w in Set.Icc 1 A, (beside S L y).at_ w * (2 * B)‖ ≤ C * (2 * B) * volume.real (Set.Icc 1 A) := norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun w hw => by
    rw [Real.norm_of_nonneg (mul_nonneg ((beside S L y).low w hw.1) (by linarith))]
    exact mul_le_mul_of_nonneg_right (f w hw y) (by linarith)
  exact (le_abs_self _).trans n

/-- What is left for the neutrino, squared, over all that can go off with an electron of the bill `w`. -/
def rest (E₀ w : ℝ) : ℝ := ∫ y, L.at_ w y * max (E₀ - w - L.cost y) 0 ^ 2 ∂ν

theorem at_billL (h1 : 1 ≤ E₀) (hA : E₀ ≤ A) (hB : E₀ - 1 ≤ B) : densityL ν S L A B E₀ 0 = ∫ w in (1 : ℝ)..E₀, S.at_ w * rest ν L E₀ w := by
  have cS := S.smooth; have cL := L.smooth; have ce := L.even
  have cg : Continuous fun z : Y × ℝ => S.at_ z.2 * (L.at_ z.2 z.1 * max (E₀ - z.2 - L.cost z.1) 0 ^ 2) := by
    have := cL.comp (by fun_prop : Continuous fun z : Y × ℝ => (z.2, z.1))
    fun_prop
  have int : Integrable (Function.uncurry fun (y : Y) (w : ℝ) => S.at_ w * (L.at_ w y * max (E₀ - w - L.cost y) 0 ^ 2)) (ν.prod (volume.restrict (Set.Icc 1 A))) := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Y)).prod (isCompact_Icc (a := (1 : ℝ)) (b := A)) |>.exists_bound_of_continuousOn cg.continuousOn
    refine Integrable.of_bound cg.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (1 : ℝ)) (b := A)))] with z hz
    exact hC z ⟨trivial, hz⟩
  have a : densityL ν S L A B E₀ 0 = ∫ w in Set.Icc 1 A, S.at_ w * rest ν L E₀ w := by
    have s : densityL ν S L A B E₀ 0 = ∫ y, (∫ w in Set.Icc 1 A, S.at_ w * (L.at_ w y * max (E₀ - w - L.cost y) 0 ^ 2)) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun y => setIntegral_congr_fun measurableSet_Icc fun w hw => ?_)
      simp only [beside]
      rw [neutrino_low (by linarith [hw.1, L.up y]), show 0 + (E₀ - L.cost y) - w = E₀ - w - L.cost y by ring, mul_assoc]
    rw [s, integral_integral_swap int]
    simp only [rest, integral_const_mul]
  rw [a, intervalIntegral.integral_of_le h1, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Set.Icc_subset_Icc_right hA) fun w hw => ?_
  have : E₀ < w := not_le.1 fun h => hw.2 ⟨hw.1.1, h⟩
  rw [rest, integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun y => ?_), integral_zero, mul_zero]
  simp only [max_eq_right (by linarith [L.up y] : E₀ - w - L.cost y ≤ 0)]; ring

/-- The part of the neutron that is left, with light among the products. -/
def staysL (A B f t : ℝ) : ℝ :=
  ‖inner ℂ (light : World (ν.prod (Products A B))) (turn (total (ν.prod (Products A B)) CompositeMasses.neutron (billL L CompositeMasses.proton A B) ((f : ℂ) • wayL S L A B)) t (light : World (ν.prod (Products A B))))‖ ^ 2

/-- **The law with light.** The neutrino has the bill that the electron and the light leave. -/
theorem decays_light (hA : neutronCutoffExact ≤ A) (hB : neutronCutoffExact - 1 < B) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun f : ℝ => staysL ν S L A B f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * ∫ w in (1 : ℝ)..neutronCutoffExact, S.at_ w * rest ν L neutronCutoffExact w) * τ))) := by
  rw [← at_billL ν S L (by linarith [cutoff_bounds.1]) hA hB.le]
  obtain ⟨K, hK⟩ := densityL_smooth ν S L (A := A) (E₀ := neutronCutoffExact) (B := B) (by linarith [cutoff_bounds.1])
  exact decays CompositeMasses.neutron _ _ (densityL_sums ν S L A B neutronCutoffExact) (fun r => denseL ν S L _ A B _ r) (sub_pos.2 hB) hK hτ
end any

/-! ## The light of the electron -/

/-- Waves of light that the electron pulls on: the bill `ω` of a unit of each, and the mean number `m` of units for an electron with the bill `w`. -/
structure Waves (J : Type*) where
  ω : J → ℝ
  open_ : ∀ j, 0 < ω j
  m : J → ℝ → ℝ
  smooth : ∀ j, Continuous (m j)
  low : ∀ j w, 0 ≤ m j w

/-- An example: one wave, and an electron that starts at rest pulls more on it the more it has. -/
def oneWave : Waves Unit where
  ω _ := 1
  open_ _ := one_pos
  m _ w := w ^ 2
  smooth _ := by fun_prop
  low _ w := sq_nonneg w

section waves
variable {J : Type*} [Fintype J] [DecidableEq J] (V : Waves J) (N : ℕ)

/-- Up to `N` units in each wave, each with the part that `E8Transitions.SuddenLight.part_is` gives. -/
def shed : Shed (J → Fin (N + 1)) where
  at_ w y := ∏ j, part (V.m j w) (y j)
  smooth := by
    refine continuous_prod_of_discrete_right.2 fun y => continuous_finsetProd _ fun j _ => ?_
    have := V.smooth j
    have c : ∀ n : ℕ, Continuous fun w => Real.exp (-V.m j w) * V.m j w ^ n / n.factorial := fun n => by fun_prop
    exact c (y j)
  low w y := prod_nonneg fun j _ => part_nonneg (V.low j w) _
  cost y := ∑ j, (y j : ℝ) * V.ω j
  even := continuous_of_discreteTopology
  up y := sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (V.open_ j).le

theorem rest_is (E₀ w : ℝ) : rest Measure.count (shed V N) E₀ w = ∑ y : J → Fin (N + 1), (∏ j, part (V.m j w) (y j)) * max (E₀ - w - ∑ j, (y j : ℝ) * V.ω j) 0 ^ 2 := by
  rw [rest, integral_count]; rfl

/-- The part of a wave with up to `N` units. -/
def upTo (m : ℝ) : ℝ := ∑ n : Fin (N + 1), part m n

theorem upTo_low {m : ℝ} (hm : 0 ≤ m) : 0 ≤ upTo N m := sum_nonneg fun _ _ => part_nonneg hm _

theorem upTo_high {m : ℝ} (hm : 0 ≤ m) : upTo N m ≤ 1 := by
  rw [upTo, Fin.sum_univ_eq_sum_range (part m)]
  exact sum_le_hasSum _ (fun n _ => part_nonneg hm n) (parts_whole m)

/-- What is above `N` units, together with the units below, is not more than the mean number. -/
theorem units_kept {m : ℝ} (hm : 0 ≤ m) : (N + 1) * (1 - upTo N m) + ∑ n : Fin (N + 1), (n : ℝ) * part m n ≤ m := by
  rw [upTo, Fin.sum_univ_eq_sum_range (part m), Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ℝ) * part m n)]
  have a := (hasSum_nat_add_iff' (N + 1)).2 (parts_whole m)
  have b := (hasSum_nat_add_iff' (N + 1)).2 (parts_mean m)
  have c := hasSum_le (fun n => mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : ((N : ℝ) + 1) ≤ ((n + (N + 1) : ℕ) : ℝ)) (part_nonneg hm _)) (a.mul_left ((N : ℝ) + 1)) b
  linarith

theorem short_product {ι : Type*} (s : Finset ι) (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) : 1 - ∏ i ∈ s, q i ≤ ∑ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have p1 := prod_le_one₀ (s := s) (fun i _ => h0 i) (fun i _ => h1 i)
    nlinarith [h0 a, h1 a]

/-- **Light takes from the neutrino, and it gives nothing.** -/
theorem rest_high (E₀ w : ℝ) : rest Measure.count (shed V N) E₀ w ≤ max (E₀ - w) 0 ^ 2 := by
  rw [rest_is]
  calc _ ≤ ∑ y : J → Fin (N + 1), (∏ j, part (V.m j w) (y j)) * max (E₀ - w) 0 ^ 2 := sum_le_sum fun y _ => by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_self _ ((shed V N).up y)) le_rfl) 2) ((shed V N).low w y)
    _ = (∏ j, upTo N (V.m j w)) * max (E₀ - w) 0 ^ 2 := by rw [← sum_mul]; simp only [upTo]; rw [Fintype.prod_sum]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (prod_le_one₀ (fun j _ => upTo_low N (V.low j w)) fun j _ => upTo_high N (V.low j w))

/-- **What it takes has a bound, and only the bill of the light counts, not its number.** So a great number of waves with a very small bill does nothing. -/
theorem rest_low {E₀ w : ℝ} (h : 0 ≤ E₀ - w) (all : ∀ j, E₀ - w ≤ (N + 1) * V.ω j) : (E₀ - w) ^ 2 - 2 * (E₀ - w) * ∑ j, V.m j w * V.ω j ≤ rest Measure.count (shed V N) E₀ w := by
  rw [rest_is]
  set D := E₀ - w
  let q : J → Fin (N + 1) → ℝ := fun j n => part (V.m j w) n
  have q0 : ∀ j n, 0 ≤ q j n := fun j n => part_nonneg (V.low j w) _
  have whole : ∑ y : J → Fin (N + 1), ∏ j, q j (y j) = ∏ j, upTo N (V.m j w) := by simp only [upTo, q]; rw [Fintype.prod_sum]
  -- the mean of one wave, with all the others there
  have one : ∀ j, ∑ y : J → Fin (N + 1), (∏ i, q i (y i)) * (y j : ℝ) ≤ ∑ n : Fin (N + 1), (n : ℝ) * q j n := fun j => by
    have e : ∀ y : J → Fin (N + 1), (∏ i, q i (y i)) * (y j : ℝ) = ∏ i, (if i = j then (y i : ℝ) * q i (y i) else q i (y i)) := fun y => by
      rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => if i = j then (y i : ℝ) * q i (y i) else q i (y i)) (mem_univ j), ite_eq_left rfl,
        prod_congr rfl fun i hi => (ite_eq_right (ne_of_mem_erase hi) : (if i = j then (y i : ℝ) * q i (y i) else q i (y i)) = _)]
      ring
    simp only [e]
    rw [← Fintype.prod_sum (fun i (n : Fin (N + 1)) => if i = j then (n : ℝ) * q i n else q i n), ← mul_prod_erase univ _ (mem_univ j)]
    simp only [ite_true]
    refine mul_le_of_le_one_right (sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (q0 _ _)) (prod_le_one₀ (fun i _ => sum_nonneg fun n _ => ?_) fun i hi => ?_)
    · split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (q0 _ _)
      · exact q0 _ _
    · simp only [ite_eq_right (ne_of_mem_erase hi)]; exact upTo_high N (V.low i w)
  have below : ∑ y : J → Fin (N + 1), (∏ j, q j (y j)) * (D ^ 2 - 2 * D * ∑ j, (y j : ℝ) * V.ω j) ≤ ∑ y : J → Fin (N + 1), (∏ j, q j (y j)) * max (D - ∑ j, (y j : ℝ) * V.ω j) 0 ^ 2 := sum_le_sum fun y _ => by
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => q0 _ _)
    have c := (shed V N).up y
    change 0 ≤ ∑ j, (y j : ℝ) * V.ω j at c
    set s := ∑ j, (y j : ℝ) * V.ω j
    rcases le_total s D with l | l
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; nlinarith
  refine le_trans ?_ below
  have split : ∑ y : J → Fin (N + 1), (∏ j, q j (y j)) * (D ^ 2 - 2 * D * ∑ j, (y j : ℝ) * V.ω j) = D ^ 2 * ∏ j, upTo N (V.m j w) - 2 * D * ∑ j, V.ω j * ∑ y : J → Fin (N + 1), (∏ i, q i (y i)) * (y j : ℝ) := by
    rw [← whole]
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · rw [← sum_mul, mul_comm]
    · simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring
  rw [split]
  have k : ∀ j, D * (1 - upTo N (V.m j w)) + V.ω j * ∑ y : J → Fin (N + 1), (∏ i, q i (y i)) * (y j : ℝ) ≤ V.m j w * V.ω j := fun j => by
    have u := units_kept N (V.low j w)
    have o := (V.open_ j).le
    have a := mul_le_mul_of_nonneg_left (one j) o
    have b := mul_le_mul_of_nonneg_right (all j) (sub_nonneg.2 (upTo_high N (V.low j w)))
    have c := mul_le_mul_of_nonneg_left u o
    simp only [q] at a
    nlinarith
  have K := sum_le_sum fun j (_ : j ∈ univ) => k j
  rw [sum_add_distrib, ← mul_sum] at K
  have P := short_product univ (fun j => upTo N (V.m j w)) (fun j => upTo_low N (V.low j w)) fun j => upTo_high N (V.low j w)
  have T : 0 ≤ ∑ j, (1 - upTo N (V.m j w)) := sum_nonneg fun j _ => sub_nonneg.2 (upTo_high N (V.low j w))
  have DP := mul_le_mul_of_nonneg_left P (sq_nonneg D)
  have DK := mul_le_mul_of_nonneg_left K (by linarith : 0 ≤ 2 * D)
  nlinarith [mul_nonneg (sq_nonneg D) T]

theorem part_start (m : ℝ) (n : ℕ) : HasDerivAt (fun s => part (s * m) n) (if n = 0 then -m else if n = 1 then m else 0) 0 := by
  have l : HasDerivAt (fun s : ℝ => s * m) (1 * m) 0 := (hasDerivAt_id 0).mul_const m
  have d := ((l.neg.exp).mul (l.pow n)).div_const (n.factorial : ℝ)
  unfold part
  refine d.congr_deriv ?_
  rcases n with _ | _ | n <;> simp

theorem part_zero (n : ℕ) : part 0 n = if n = 0 then 1 else 0 := by
  rcases n with _ | n <;> simp [part]

/-- **To first order, one wave at a time**: with one unit in the wave `j`, less with none. `f` is anything that is read. -/
theorem first (hN : 1 ≤ N) (m : J → ℝ) (f : (J → Fin (N + 1)) → ℝ) :
    HasDerivAt (fun s => ∑ y : J → Fin (N + 1), (∏ j, part (s * m j) (y j)) * f y) (∑ j, m j * (f (Pi.single j ⟨1, by omega⟩) - f 0)) 0 := by
  have d : ∀ y : J → Fin (N + 1), HasDerivAt (fun s => (∏ j, part (s * m j) (y j)) * f y) ((∑ j, (∏ i ∈ univ.erase j, part (0 * m i) (y i)) • (if (y j : ℕ) = 0 then -m j else if (y j : ℕ) = 1 then m j else 0)) * f y) 0 :=
    fun y => (HasDerivAt.fun_finsetProd fun j _ => part_start (m j) (y j)).mul_const _
  refine (HasDerivAt.fun_sum fun y _ => d y).congr_deriv ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let o : Fin (N + 1) := ⟨1, by omega⟩
  have ne : (Pi.single j o : J → Fin (N + 1)) ≠ 0 := fun h => by have := congrFun h j; simp [o, Fin.ext_iff] at this
  have z : ∀ y : J → Fin (N + 1), y ∉ ({Pi.single j o, 0} : Finset _) → (∏ i ∈ univ.erase j, part (0 * m i) (y i)) • (if (y j : ℕ) = 0 then -m j else if (y j : ℕ) = 1 then m j else 0) * f y = 0 := fun y hy => by
    by_cases r : ∀ i ∈ univ.erase j, (y i : ℕ) = 0
    · have off : ∀ i, i ≠ j → y i = 0 := fun i hi => Fin.ext (r i (mem_erase.2 ⟨hi, mem_univ _⟩))
      have a : (y j : ℕ) ≠ 0 := fun h => hy (by
        rw [mem_insert, mem_singleton]; right; funext i
        by_cases e : i = j
        · subst e; exact Fin.ext h
        · exact off i e)
      have b : (y j : ℕ) ≠ 1 := fun h => hy (by
        rw [mem_insert]; left; funext i
        by_cases e : i = j
        · subst e; rw [Pi.single_eq_same]; exact Fin.ext h
        · rw [Pi.single_eq_of_ne e]; exact off i e)
      rw [ite_eq_right a, ite_eq_right b, smul_zero, zero_mul]
    · push Not at r
      obtain ⟨i, hi, h⟩ := r
      rw [prod_eq_zero hi (by rw [zero_mul, part_zero, ite_eq_right h]), zero_smul, zero_mul]
  rw [← sum_subset (subset_univ ({Pi.single j o, 0} : Finset (J → Fin (N + 1)))) fun y _ hy => z y hy, sum_pair ne]
  have p1 : ∏ i ∈ univ.erase j, part (0 * m i) ((Pi.single j o : J → Fin (N + 1)) i) = 1 := prod_eq_one fun i hi => by
    rw [Pi.single_eq_of_ne (ne_of_mem_erase hi), zero_mul, part_zero]; simp
  have p2 : ∏ i ∈ univ.erase j, part (0 * m i) ((0 : J → Fin (N + 1)) i) = 1 := prod_eq_one fun i _ => by rw [zero_mul, part_zero]; simp
  rw [p1, p2, Pi.single_eq_same]
  simp [o]; ring

/-- The phase integral with the light of the electron. -/
def shedFactor (S : Weighing) (E₀ : ℝ) : ℝ := ∫ w in (1 : ℝ)..E₀, S.at_ w * rest Measure.count (shed V N) E₀ w

omit [DecidableEq J] in
/-- **The law of the neutron with light**, for the pulled electron. -/
theorem neutron_sheds {A B : ℝ} (hA : neutronCutoffExact ≤ A) (hB : neutronCutoffExact - 1 < B) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun f : ℝ => staysL Measure.count pulled (shed V N) A B f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * shedFactor V N pulled neutronCutoffExact) * τ))) :=
  decays_light _ pulled _ hA hB hτ

theorem rest_continuous (E₀ : ℝ) : Continuous (rest Measure.count (shed V N) E₀) := by
  have e : rest Measure.count (shed V N) E₀ = fun w => ∑ y : J → Fin (N + 1), (shed V N).at_ w y * max (E₀ - w - (shed V N).cost y) 0 ^ 2 := funext fun w => by rw [rest, integral_count]
  rw [e]
  exact continuous_finsetSum _ fun y _ => ((shed V N).smooth.comp (by fun_prop : Continuous fun w : ℝ => (w, y))).mul (by fun_prop)

/-- **The light makes the phase integral smaller**, and by no more than twice its mean bill times what the neutrino has. -/
theorem shed_between (S : Weighing) {E₀ : ℝ} (h1 : 1 ≤ E₀) (all : ∀ j, E₀ - 1 ≤ (N + 1) * V.ω j) :
    (∫ w in (1 : ℝ)..E₀, S.at_ w * (E₀ - w) ^ 2) - (∫ w in (1 : ℝ)..E₀, S.at_ w * (2 * (E₀ - w) * ∑ j, V.m j w * V.ω j)) ≤ shedFactor V N S E₀ ∧ shedFactor V N S E₀ ≤ ∫ w in (1 : ℝ)..E₀, S.at_ w * (E₀ - w) ^ 2 := by
  have cS := S.smooth
  have cR := rest_continuous V N E₀
  have cm := V.smooth
  have i1 : IntervalIntegrable (fun w => S.at_ w * (E₀ - w) ^ 2) volume 1 E₀ := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun w => S.at_ w * (2 * (E₀ - w) * ∑ j, V.m j w * V.ω j)) volume 1 E₀ := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun w => S.at_ w * rest Measure.count (shed V N) E₀ w) volume 1 E₀ := Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_mono_on h1 (i1.sub i2) i3 fun w hw => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (rest_low V N (sub_nonneg.2 hw.2) fun j => by linarith [all j, hw.1]) (S.low w hw.1)
  · refine intervalIntegral.integral_mono_on h1 i3 i1 fun w hw => mul_le_mul_of_nonneg_left ?_ (S.low w hw.1)
    have := rest_high V N E₀ w
    rwa [max_eq_left (sub_nonneg.2 hw.2)] at this
end waves

/-! ## The number -/

/-- **All waves up to the bill `Λ`, to first order**, with `units dω/ω` of them. `D` is what the electron leaves. A wave below `D` takes its bill from the neutrino. One above can not go off, and the way with no light is smaller. -/
theorem taken {D Λ : ℝ} (hD : 0 < D) (h : D ≤ Λ) (u : ℝ) : ∫ ω in (0 : ℝ)..Λ, u / ω * (max (D - ω) 0 ^ 2 - D ^ 2) = u * D ^ 2 * (Real.log (D / Λ) - 3 / 2) := by
  have e1 : Set.EqOn (fun ω => u * (ω - 2 * D)) (fun ω => u / ω * (max (D - ω) 0 ^ 2 - D ^ 2)) (Set.uIoo 0 D) := fun ω hω => by
    rw [Set.uIoo_of_le hD.le] at hω
    have := hω.1.ne'
    simp only [max_eq_left (sub_nonneg.2 hω.2.le)]; field_simp; ring
  have e2 : Set.EqOn (fun ω => -(u * D ^ 2) * ω⁻¹) (fun ω => u / ω * (max (D - ω) 0 ^ 2 - D ^ 2)) (Set.uIcc D Λ) := fun ω hω => by
    rw [Set.uIcc_of_le h] at hω
    simp only [max_eq_right (sub_nonpos.2 hω.1)]; ring
  have i1 : IntervalIntegrable (fun ω => u * (ω - 2 * D)) volume 0 D := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun ω => -(u * D ^ 2) * ω⁻¹) volume D Λ := (intervalIntegral.intervalIntegrable_inv (fun ω hω => by
    rw [Set.uIcc_of_le h] at hω; exact (hD.trans_le hω.1).ne') continuousOn_id).const_mul _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.congr_uIoo e1) (i2.congr_uIoo fun ω hω => e2 (Set.uIoo_subset_uIcc_self hω)),
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_inv_of_pos hD (hD.trans_le h), intervalIntegral.integral_sub (by simp) (by simp), integral_id, intervalIntegral.integral_const,
    Real.log_div hD.ne' (hD.trans_le h).ne', Real.log_div (hD.trans_le h).ne' hD.ne', smul_eq_mul]
  ring

/-- **It is a term of the outer correction that `tools/neutron_rc_certificate.py` has as an input**: `(α/2π) · 4 (artanh β/β − 1)(ln 2D − 3/2)`. The `Λ` that is left over, `ln 2Λ`, does not depend on what the neutrino has. -/
theorem outer_term {D Λ : ℝ} (hD : 0 < D) (h : D ≤ Λ) (α β : ℝ) :
    ∫ ω in (0 : ℝ)..Λ, units α β / ω * (max (D - ω) 0 ^ 2 - D ^ 2) = D ^ 2 * (α / (2 * Real.pi) * (4 * (Real.artanh β / β - 1) * (Real.log (2 * D) - 3 / 2)) - units α β * Real.log (2 * Λ)) := by
  have p := Real.pi_pos.ne'
  rw [taken hD h, units, Real.log_div hD.ne' (hD.trans_le h).ne', Real.log_mul two_ne_zero hD.ne', Real.log_mul two_ne_zero (hD.trans_le h).ne']
  field_simp; ring

end HadronTransitions.NeutronLight
