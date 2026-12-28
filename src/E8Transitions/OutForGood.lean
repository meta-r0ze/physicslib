import E8Transitions.OpenRoom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Does the pair come back in the full pulse?

`PulseShare.some_tick` has the event in the whole pulse, but in a world of four states, and there the pair swings up and back. `OpenRoom.parts` has a pair that parts for good, but only after the event, with no pulse that could undo it. This module puts the two together: the pulse goes on all the time, and the pair can leave with any momentum.

**The world.** Two waves of light in one wave of their own, with the bill `ε`, or a pair with the momenta `q` and `−q`, each momentum with its own bill. The light goes over to the momentum `q` with the amplitude `h q`, and back. One pulse of the total, with nothing left out (`alone`, `meet`, `turn`).

* `thin_twice`: a smooth packet of waves that all move has an amplitude that falls off as the square of the time.
* `ends_as`: so there is a history of the whole that ends as the free pair. The pulse no longer touches it.
* `light_leaves`: **start with the light alone. Then the amplitude to find the free pair on its way goes to a number, and this number is not zero.** This holds for each coupling that the packet sees, weak or strong, and to all orders. `pair_leaves` is this for the matter of `RootHop`, with any mass above zero.
* `into_light`: **the same for a decay.** What sits in one wave and can go over to two waves of light does so, and a part of it never comes back.

Why the number is not zero: if it were, the light would have no part in this history at any time. Then the pulse would act on it as if there was no light, so it would be the free path at all times, and that one meets the light at the start.

**How much** is by number (`tools/pair_leaves.py`). If the bill of the light is in the band of the pair, at last all of it leaves. If it is below two masses, it stays, but for a small part of second order. That small part goes off because bare light is not the state that is at rest in the whole pulse.

**Limits.** The light is one state, and does not move off by itself. The pair moves along one axis, the coupling `h` is given and smooth, and the two of the pair do not act on each other.
-/

noncomputable section
namespace E8Transitions.OutForGood
open Filter Topology MeasureTheory intervalIntegral

section World
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The pulse of a bill `H` for the time `t`. -/
def turn (H : K →L[ℂ] K) (t : ℝ) : K →L[ℂ] K := NormedSpace.exp (t • ((-Complex.I) • H))

theorem turn_unitary {H : K →L[ℂ] K} (h : IsSelfAdjoint H) (t : ℝ) : turn H t ∈ unitary (K →L[ℂ] K) := by
  let _ : NormedAlgebra ℚ (K →L[ℂ] K) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, h.star_eq]
  simp

theorem turn_norm {H : K →L[ℂ] K} (h : IsSelfAdjoint H) (t : ℝ) (v : K) : ‖turn H t v‖ = ‖v‖ := ContinuousLinearMap.norm_map_of_mem_unitary (turn_unitary h t) v

theorem turn_add (H : K →L[ℂ] K) (s t : ℝ) : turn H (s + t) = turn H s * turn H t := by
  let _ : NormedAlgebra ℚ (K →L[ℂ] K) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [turn, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

omit [CompleteSpace K] in
theorem turn_zero (H : K →L[ℂ] K) : turn H 0 = 1 := by simp [turn]

theorem turn_back (H : K →L[ℂ] K) (t : ℝ) (v : K) : turn H t (turn H (-t) v) = v := by
  rw [← mul_apply_eq_comp, ← turn_add, add_neg_cancel, turn_zero]; rfl

theorem turn_deriv (H : K →L[ℂ] K) (t : ℝ) : HasDerivAt (turn H) (turn H t * ((-Complex.I) • H)) t := hasDerivAt_exp_smul_const ((-Complex.I) • H) t
theorem turn_deriv' (H : K →L[ℂ] K) (t : ℝ) : HasDerivAt (turn H) (((-Complex.I) • H) * turn H t) t := hasDerivAt_exp_smul_const' ((-Complex.I) • H) t

omit [CompleteSpace K] in
/-- A moving map on a moving vector. -/
theorem apply_deriv {A : ℝ → K →L[ℂ] K} {A' : K →L[ℂ] K} {ψ : ℝ → K} {ψ' : K} {t : ℝ} (dA : HasDerivAt A A' t) (dψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun t => A t (ψ t)) (A' (ψ t) + A t ψ') t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ K K ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dA).clm_apply dψ

theorem path_deriv (H : K →L[ℂ] K) (v : K) (t : ℝ) : HasDerivAt (fun t => turn H t v) ((-Complex.I) • H (turn H t v)) t := by
  have := apply_deriv (turn_deriv' H t) (hasDerivAt_const t v)
  simpa using this

/-- A path seen from the pulse: what is left is what the two bills differ by. -/
theorem seen_deriv (H H₀ : K →L[ℂ] K) {ψ : ℝ → K} (free : ∀ t, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => turn H (-t) (ψ t)) (turn H (-t) (Complex.I • (H - H₀) (ψ t))) t := by
  have d : HasDerivAt (fun t : ℝ => turn H (-t)) (-(turn H (-t) * ((-Complex.I) • H))) t := by
    refine ((turn_deriv H (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    simp
  refine (apply_deriv d (free t)).congr_deriv ?_
  simp only [neg_apply, mul_apply_eq_comp, smul_apply, sub_apply, map_smul, map_sub, smul_sub, neg_smul, map_neg]
  abel

/-- **If the two bills differ less and less along a free path, a whole path ends as it.** -/
theorem ends_as {H H₀ : K →L[ℂ] K} (h : IsSelfAdjoint H) {ψ : ℝ → K} (free : ∀ t, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) {C : ℝ}
    (thin : ∀ t, 1 ≤ t → ‖(H - H₀) (ψ t)‖ ≤ C / t ^ 2) : ∃ φ, Tendsto (fun t => ‖turn H t φ - ψ t‖) atTop (𝓝 0) := by
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (thin 1 le_rfl)
  let F : ℝ → K := fun t => turn H (-t) (ψ t)
  have near : ∀ t, 1 ≤ t → ∀ s, t ≤ s → ‖F s - F t‖ ≤ C / t := fun t ht s hs => by
    have t0 : 0 < t := by linarith
    have bd : ∀ x, 0 < x → HasDerivAt (fun x => C / t - C / x) (C / x ^ 2) x := fun x hx => by
      have := ((hasDerivAt_inv hx.ne').const_mul C).const_sub (C / t)
      simpa [div_eq_mul_inv] using this
    have B := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t) (b := s) (f := fun x => F x - F t) (f' := fun x => turn H (-x) (Complex.I • (H - H₀) (ψ x)))
      (B := fun x => C / t - C / x) (B' := fun x => C / x ^ 2)
      (fun x _ => ((seen_deriv H H₀ free x).sub_const _).continuousAt.continuousWithinAt) (fun x _ => ((seen_deriv H H₀ free x).sub_const _).hasDerivWithinAt) (by simp)
      (fun x hx => (bd x (by linarith [hx.1])).continuousAt.continuousWithinAt) (fun x hx => (bd x (by linarith [hx.1])).hasDerivWithinAt) (fun x hx => by
        rw [turn_norm h, norm_smul, Complex.norm_I, one_mul]; exact thin x (ht.trans hx.1)) (Set.right_mem_Icc.2 hs)
    have : 0 ≤ C / s := div_nonneg C0 (by linarith)
    have B' : ‖F s - F t‖ ≤ C / t - C / s := B
    linarith
  have cau : CauchySeq F := by
    refine Metric.cauchySeq_iff'.2 fun ε he => ⟨max 1 (C / ε + 1), fun s hs => ?_⟩
    have p := le_max_left 1 (C / ε + 1)
    have q := le_max_right 1 (C / ε + 1)
    rw [dist_eq_norm]
    refine (near _ p s hs).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have : C / ε < max 1 (C / ε + 1) := by linarith
    rw [div_lt_iff₀ he] at this; linarith
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨φ, ?_⟩
  have := (tendsto_const_nhds (x := φ)).sub hφ |>.norm
  rw [sub_self, norm_zero] at this
  refine this.congr fun t => ?_
  rw [← turn_norm h t, map_sub, turn_back]

/-- **A history that ends as a free path met the light.** `P` reads the light. If the two bills differ only where `P` or its change reads something, and the free path is seen at the start, then `P` reads something at some time. -/
theorem must_meet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {H H₀ : K →L[ℂ] K} (h₀ : IsSelfAdjoint H₀) {ψ : ℝ → K} (free : ∀ t, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) {φ : K}
    (hφ : Tendsto (fun t => ‖turn H t φ - ψ t‖) atTop (𝓝 0)) (P : K →L[ℂ] F) (only : ∀ ξ, P ξ = 0 → P (H ξ) = 0 → (H - H₀) ξ = 0) (seen : (H - H₀) (ψ 0) ≠ 0) : ∃ t₀, P (turn H t₀ φ) ≠ 0 := by
  by_contra none
  push Not at none
  have bill : ∀ t, P (H (turn H t φ)) = 0 := fun t => by
    have d := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_deriv H φ t)
    have z : HasDerivAt (fun t => P (turn H t φ)) 0 t := by simpa only [none] using hasDerivAt_const t (0 : F)
    have : P ((-Complex.I) • H (turn H t φ)) = 0 := d.unique z
    simpa using this
  have same : ∀ t, H (turn H t φ) = H₀ (turn H t φ) := fun t => sub_eq_zero.1 (by simpa using only _ (none t) (bill t))
  have both : ∀ t, HasDerivAt (fun t => turn H t φ - ψ t) ((-Complex.I) • H₀ (turn H t φ - ψ t)) t := fun t => by
    refine ((path_deriv H φ t).sub (free t)).congr_deriv ?_
    rw [same, map_sub, smul_sub]
  have still : ∀ t, turn H₀ (-t) (turn H t φ - ψ t) = φ - ψ 0 := fun t => by
    have flat := is_const_of_deriv_eq_zero (f := fun t => turn H₀ (-t) (turn H t φ - ψ t)) (fun t => (seen_deriv H₀ H₀ both t).differentiableAt) (fun t => by
      rw [(seen_deriv H₀ H₀ both t).deriv]; simp) t 0
    simpa [turn_zero] using flat
  have size : ∀ t, ‖turn H t φ - ψ t‖ = ‖φ - ψ 0‖ := fun t => by rw [← still t, turn_norm h₀]
  have zero : ‖φ - ψ 0‖ = 0 := by
    simp_rw [size] at hφ
    exact tendsto_nhds_unique tendsto_const_nhds hφ
  have e : φ = ψ 0 := sub_eq_zero.1 (norm_eq_zero.1 zero)
  have := same 0
  rw [turn_zero, one_apply_eq_self, e] at this
  exact seen (by simpa using sub_eq_zero.2 this)

/-- **What starts as light has a part that goes off for good.** `l` is the light. If the two bills differ only where `l` takes part, and the free path is seen by `l` at some time, then `l` has at all late times an overlap with a free path that goes to a number that is not zero. -/
theorem gets_away {H H₀ : K →L[ℂ] K} (h : IsSelfAdjoint H) (h₀ : IsSelfAdjoint H₀) {ψ : ℝ → K} (free : ∀ t, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) {C : ℝ}
    (thin : ∀ t, 1 ≤ t → ‖(H - H₀) (ψ t)‖ ≤ C / t ^ 2) (l : K) (only : ∀ ξ, inner ℂ l ξ = 0 → inner ℂ l (H ξ) = 0 → (H - H₀) ξ = 0) (seen : (H - H₀) (ψ 0) ≠ 0) :
    ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ (turn H s l) (ψ (s + t₀))) atTop (𝓝 c) := by
  obtain ⟨φ, hφ⟩ := ends_as h free thin
  have some := must_meet h₀ free hφ (innerSL ℂ l) only seen
  obtain ⟨t₀, c0⟩ := some
  refine ⟨t₀, _, c0, ?_⟩
  have inn : ∀ s, inner ℂ (turn H s l) (turn H (s + t₀) φ) = inner ℂ l (turn H t₀ φ) := fun s => by
    rw [turn_add, mul_apply_eq_comp]
    exact ContinuousLinearMap.inner_map_map_of_mem_unitary (turn_unitary h s) _ _
  have gap : Tendsto (fun s => inner ℂ (turn H s l) (ψ (s + t₀) - turn H (s + t₀) φ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => ‖l‖ * ‖turn H (s + t₀) φ - ψ (s + t₀)‖) (fun s => ?_) ?_
    · refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [turn_norm h, norm_sub_rev]
    · simpa using (hφ.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)).const_mul ‖l‖
  have := gap.add_const (inner ℂ l (turn H t₀ φ))
  rw [zero_add] at this
  refine this.congr fun s => ?_
  rw [inner_sub_right, inn, sub_add_cancel]

end World

/-- The packet `G`, each momentum turning at the rate `E`. -/
def wave (E : ℝ → ℝ) (a b : ℝ) (G : ℝ → ℂ) (t : ℝ) : ℂ := ∫ q in a..b, G q * Complex.exp (((-t * E q : ℝ) : ℂ) * Complex.I)

/-- What one integration by parts makes of a packet. -/
def next (G G' : ℝ → ℂ) (v v' : ℝ → ℝ) (q : ℝ) : ℂ := (G' q * v q - G q * v' q) / (v q : ℂ) ^ 2

theorem wave_le (E : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (G : ℝ → ℂ) (t : ℝ) : ‖wave E a b G t‖ ≤ ∫ q in a..b, ‖G q‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq (integral_congr fun q _ => ?_))
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **One factor of the time**, for a packet that is zero at its ends. -/
theorem once {E v v' : ℝ → ℝ} {G G' : ℝ → ℂ} {a b : ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (dv : ∀ q ∈ Set.uIcc a b, HasDerivAt v (v' q) q) (cv : ContinuousOn v' (Set.uIcc a b)) (cv0 : Continuous v)
    (dG : ∀ q ∈ Set.uIcc a b, HasDerivAt G (G' q) q) (cG : ContinuousOn G' (Set.uIcc a b)) (up : ∀ q ∈ Set.uIcc a b, v q ≠ 0) (ga : G a = 0) (gb : G b = 0) (t : ℝ) :
    (t * Complex.I) * wave E a b G t = wave E a b (next G G' v v') t := by
  have v0 : ∀ q ∈ Set.uIcc a b, ((v q : ℝ) : ℂ) ≠ 0 := fun q hq => by exact_mod_cast up q hq
  have cG0 : ContinuousOn G (Set.uIcc a b) := fun q hq => (dG q hq).continuousAt.continuousWithinAt
  have cvc : ContinuousOn (fun q => ((v q : ℝ) : ℂ)) (Set.uIcc a b) := (Complex.continuous_ofReal.comp cv0).continuousOn
  have cvc' : ContinuousOn (fun q => ((v' q : ℝ) : ℂ)) (Set.uIcc a b) := Complex.continuous_ofReal.comp_continuousOn cv
  have du : ∀ q ∈ Set.uIcc a b, HasDerivAt (fun q => G q / v q) (next G G' v v' q) q := fun q hq => (dG q hq).div (dv q hq).ofReal_comp (v0 q hq)
  have cu : ContinuousOn (next G G' v v') (Set.uIcc a b) := ((cG.mul cvc).sub (cG0.mul cvc')).div (cvc.pow 2) fun q hq => pow_ne_zero 2 (v0 q hq)
  let w : ℝ → ℂ := fun q => Complex.exp (((-t * E q : ℝ) : ℂ) * Complex.I)
  have dw : ∀ q ∈ Set.uIcc a b, HasDerivAt w (w q * (((-t * v q : ℝ) : ℂ) * Complex.I)) q := fun q _ =>
    (((rise q).const_mul (-t)).ofReal_comp.mul_const Complex.I).cexp
  have cw : Continuous w := by
    have : Continuous E := continuous_iff_continuousAt.2 fun q => (rise q).continuousAt
    simp only [w]; fun_prop
  have cw' : Continuous fun q => w q * (((-t * v q : ℝ) : ℂ) * Complex.I) := by fun_prop
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul du dw cu.intervalIntegrable (cw'.intervalIntegrable a b)
  have left : ∫ q in a..b, G q / v q * (w q * (((-t * v q : ℝ) : ℂ) * Complex.I)) = -((t * Complex.I) * wave E a b G t) := by
    rw [wave, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine integral_congr fun q hq => ?_
    have := v0 q hq
    simp only [w]; push_cast; field_simp
  rw [ga, gb, left] at parts
  simp only [zero_div, zero_mul, sub_zero, zero_sub] at parts
  exact neg_injective parts

/-- What two integrations by parts make of a packet. -/
def twice (G G₁ G₂ : ℝ → ℂ) (v v₁ v₂ : ℝ → ℝ) (q : ℝ) : ℂ :=
  next (next G G₁ v v₁) (fun q => (((G₂ q * v q + G₁ q * v₁ q) - (G₁ q * v₁ q + G q * v₂ q)) * (v q : ℂ) ^ 2 - (G₁ q * v q - G q * v₁ q) * (2 * (v q : ℂ) * v₁ q)) / ((v q : ℂ) ^ 2) ^ 2) v v₁ q

/-- **Two factors of the time**, with the number written out. -/
theorem thin_by {E v v₁ v₂ : ℝ → ℝ} {G G₁ G₂ : ℝ → ℂ} {a b : ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (dv : ∀ q, HasDerivAt v (v₁ q) q) (ddv : ∀ q, HasDerivAt v₁ (v₂ q) q) (c₂ : Continuous v₂)
    (dG : ∀ q, HasDerivAt G (G₁ q) q) (ddG : ∀ q, HasDerivAt G₁ (G₂ q) q) (C₂ : Continuous G₂) (hab : a ≤ b) (up : ∀ q ∈ Set.Icc a b, 0 < v q)
    (ga : G a = 0) (gb : G b = 0) (ga' : G₁ a = 0) (gb' : G₁ b = 0) {t : ℝ} (ht : 1 ≤ t) : ‖wave E a b G t‖ ≤ (∫ q in a..b, ‖twice G G₁ G₂ v v₁ v₂ q‖) / t ^ 2 := by
  have v0 : ∀ q ∈ Set.uIcc a b, v q ≠ 0 := fun q hq => by rw [Set.uIcc_of_le hab] at hq; exact (up q hq).ne'
  have b0 : ∀ q ∈ Set.uIcc a b, (v q : ℂ) ^ 2 ≠ 0 := fun q hq => pow_ne_zero 2 (by exact_mod_cast v0 q hq)
  have c0 : Continuous v := continuous_iff_continuousAt.2 fun q => (dv q).continuousAt
  have c1 : Continuous v₁ := continuous_iff_continuousAt.2 fun q => (ddv q).continuousAt
  have C0 : Continuous G := continuous_iff_continuousAt.2 fun q => (dG q).continuousAt
  have C1 : Continuous G₁ := continuous_iff_continuousAt.2 fun q => (ddG q).continuousAt
  have dbot : ∀ q, HasDerivAt (fun q => (v q : ℂ) ^ 2) (2 * (v q : ℂ) * v₁ q) q := fun q => ((dv q).ofReal_comp.pow 2).congr_deriv (by simp)
  have dtop : ∀ q, HasDerivAt (fun q => G₁ q * v q - G q * v₁ q) ((G₂ q * v q + G₁ q * v₁ q) - (G₁ q * v₁ q + G q * v₂ q)) q := fun q => ((ddG q).mul (dv q).ofReal_comp).sub ((dG q).mul (ddv q).ofReal_comp)
  have du : ∀ q ∈ Set.uIcc a b, HasDerivAt (next G G₁ v v₁) (_ / ((v q : ℂ) ^ 2) ^ 2) q := fun q hq => (dtop q).div (dbot q) (b0 q hq)
  have o1 := once (G' := G₁) rise (fun q _ => dv q) c1.continuousOn c0 (fun q _ => dG q) C1.continuousOn v0 ga gb t
  have o2 := once rise (fun q _ => dv q) c1.continuousOn c0 du (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun q hq => pow_ne_zero 2 (b0 q hq)) v0
    (by simp [next, ga, ga']) (by simp [next, gb, gb']) t
  have both : (t * Complex.I) * ((t * Complex.I) * wave E a b G t) = wave E a b (twice G G₁ G₂ v v₁ v₂) t := by rw [o1]; exact o2
  have size := wave_le E hab (twice G G₁ G₂ v v₁ v₂) t
  have t0 : 0 < t := by linarith
  rw [← both, norm_mul, norm_mul (_ * _), norm_mul (t : ℂ) Complex.I, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg t0.le] at size
  rw [le_div_iff₀ (by positivity)]
  have : t * (t * ‖wave E a b G t‖) = ‖wave E a b G t‖ * t ^ 2 := by ring
  linarith

/-- **The amplitude falls off as the square of the time**, for a packet that is smooth and has no waves that stand still. -/
theorem thin_twice {E v : ℝ → ℝ} {G : ℝ → ℂ} {a b : ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (vs : ContDiff ℝ 2 v) (hab : a ≤ b) (up : ∀ q ∈ Set.Icc a b, 0 < v q) (Gs : ContDiff ℝ 2 G)
    (ga : G a = 0) (gb : G b = 0) (ga' : deriv G a = 0) (gb' : deriv G b = 0) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖wave E a b G t‖ ≤ C / t ^ 2 := by
  have v1 : ContDiff ℝ 1 (deriv v) := ((contDiff_succ_iff_deriv (n := 1)).1 vs).2.2
  have G1 : ContDiff ℝ 1 (deriv G) := ((contDiff_succ_iff_deriv (n := 1)).1 Gs).2.2
  exact ⟨_, fun t ht => thin_by rise (fun q => (vs.differentiable two_ne_zero q).hasDerivAt) (fun q => (v1.differentiable one_ne_zero q).hasDerivAt) (v1.continuous_deriv le_rfl)
    (fun q => (Gs.differentiable two_ne_zero q).hasDerivAt) (fun q => (G1.differentiable one_ne_zero q).hasDerivAt) (G1.continuous_deriv le_rfl) hab up ga gb ga' gb' ht⟩

section Pair
-- What the pair can be: any compact set `X` of momenta (and of kinds), with a measure.
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

abbrev Pair := Lp ℂ 2 μ

variable {μ}

variable (μ) in
/-- What acts at each momentum by itself. -/
def each : C(X, ℂ) →L[ℂ] (Pair μ →L[ℂ] Pair μ) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 ∘L ContinuousMap.toLp ⊤ μ ℂ

theorem each_apply (f : C(X, ℂ)) (ξ : Pair μ) : each μ f ξ =ᵐ[μ] fun q => f q * ξ q := by
  have a := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (ContinuousMap.toLp ⊤ μ ℂ f) ξ
  have b := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ f
  filter_upwards [a, b] with q h1 h2
  exact h1.trans (by rw [h2]; rfl)

theorem each_one : each μ (1 : C(X, ℂ)) = 1 := by
  ext1 ξ; refine Lp.ext ((each_apply _ _).trans (.of_forall fun q => by simp))

theorem each_mul (f g : C(X, ℂ)) : each μ (f * g) = each μ f * each μ g := by
  ext1 ξ; refine Lp.ext ?_
  filter_upwards [each_apply (f * g) ξ, each_apply f (each μ g ξ), each_apply g ξ] with q h1 h2 h3
  rw [h1, mul_apply_eq_comp, h2, h3, ContinuousMap.mul_apply, mul_assoc]

/-- As a map of rings. -/
def eachHom : C(X, ℂ) →+* (Pair μ →L[ℂ] Pair μ) where
  toFun := each μ
  map_one' := each_one
  map_mul' := each_mul
  map_zero' := map_zero _
  map_add' := map_add _

theorem each_adjoint (f : C(X, ℂ)) (real : ∀ q, star (f q) = f q) : IsSelfAdjoint (each μ f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  change inner ℂ (each μ f ξ) η = inner ℂ ξ (each μ f η)
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [each_apply f ξ, each_apply f η] with q h1 h2
  have r : (starRingEnd ℂ) (f q) = f q := real q
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, r]; ring

/-- **The free pulse turns each momentum at its own rate.** -/
theorem turn_each (f : C(X, ℂ)) (t : ℝ) : turn (each μ f) t = each μ (NormedSpace.exp (t • ((-Complex.I) • f))) := by
  have e : t • ((-Complex.I) • each μ f) = eachHom (t • ((-Complex.I) • f)) := by
    change _ = each μ _
    rw [← map_smul]
    exact (((each μ).restrictScalars ℝ).map_smul t ((-Complex.I) • f)).symm
  let _ : NormedAlgebra ℚ (Pair μ →L[ℂ] Pair μ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ C(X, ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (congrArg NormedSpace.exp e).trans (NormedSpace.map_exp (eachHom (μ := μ)) (each μ).continuous _).symm

omit [MeasurableSpace X] [BorelSpace X] in
theorem exp_at (f : C(X, ℂ)) (q : X) : NormedSpace.exp f q = Complex.exp (f q) := by
  let _ : NormedAlgebra ℚ C(X, ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ q) (continuous_eval_const q) f
  rw [Complex.exp_eq_exp_ℂ]; exact this

/-- A continuous packet as a state of the pair. -/
def packet (g : C(X, ℂ)) : Pair μ := ContinuousMap.toLp 2 μ ℂ g

/-- **The free path of a packet**: each momentum turns at its rate. -/
theorem free_path (E : C(X, ℂ)) (g : C(X, ℂ)) (t : ℝ) : turn (each μ E) t (packet g) =ᵐ[μ] fun q => Complex.exp (-(t * E q) * Complex.I) * g q := by
  rw [turn_each]
  filter_upwards [each_apply (NormedSpace.exp (t • ((-Complex.I) • E))) (packet g), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with q h1 h2
  rw [h1, packet, h2, exp_at]
  congr 2
  simp; ring

variable (μ) in
/-- The world: the two waves of light in one wave of their own, or the pair with any momentum. -/
abbrev World := WithLp 2 (ℂ × Pair μ)

def pack (A : ℂ × Pair μ →L[ℂ] ℂ × Pair μ) : World μ →L[ℂ] World μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Pair μ)).symm.toContinuousLinearMap ∘L A ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Pair μ)).toContinuousLinearMap

variable (μ) in
/-- The bill with no meeting: light has `ε`, and each momentum of the pair its own rate. -/
def alone (ε : ℝ) (E : C(X, ℂ)) : World μ →L[ℂ] World μ :=
  pack (((ε : ℂ) • ContinuousLinearMap.fst ℂ ℂ (Pair μ)).prod (each μ E ∘L ContinuousLinearMap.snd ℂ ℂ (Pair μ)))

/-- The meeting: light goes over to the pair with the amplitude `h` at each momentum, and back. -/
def meet (h : Pair μ) : World μ →L[ℂ] World μ :=
  pack ((innerSL ℂ h ∘L ContinuousLinearMap.snd ℂ ℂ (Pair μ)).prod ((ContinuousLinearMap.fst ℂ ℂ (Pair μ)).smulRight h))

theorem alone_apply (ε : ℝ) (E : C(X, ℂ)) (x : World μ) : alone μ ε E x = WithLp.toLp 2 ((ε : ℂ) * x.fst, each μ E x.snd) := rfl
omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem meet_apply (h : Pair μ) (x : World μ) : meet h x = WithLp.toLp 2 (inner ℂ h x.snd, x.fst • h) := rfl

theorem alone_adjoint (ε : ℝ) (E : C(X, ℂ)) (real : ∀ q, star (E q) = E q) : IsSelfAdjoint (alone μ ε E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (alone μ ε E x) y = inner ℂ x (alone μ ε E y)
  have m := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (each_adjoint E real)) x.snd y.snd
  change inner ℂ (each μ E x.snd) y.snd = inner ℂ x.snd (each μ E y.snd) at m
  rw [alone_apply, alone_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  refine congrArg₂ (· + ·) ?_ m
  simp only [RCLike.inner_apply, map_mul]
  change y.fst * ((starRingEnd ℂ) (ε : ℂ) * (starRingEnd ℂ) x.fst) = (ε : ℂ) * y.fst * (starRingEnd ℂ) x.fst
  rw [Complex.conj_ofReal]; ring

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem meet_adjoint (h : Pair μ) : IsSelfAdjoint (meet h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (meet h x) y = inner ℂ x (meet h y)
  rw [meet_apply, meet_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (inner ℂ h x.snd) y.fst + inner ℂ (x.fst • h) y.snd = inner ℂ x.fst (inner ℂ h y.snd) + inner ℂ x.snd (y.fst • h)
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm x.snd h]
  simp only [RCLike.inner_apply]; ring

/-- The state with light only, and the free path of a pair. -/
def light : World μ := WithLp.toLp 2 (1, 0)
def out (E g : C(X, ℂ)) (t : ℝ) : World μ := WithLp.toLp 2 (0, turn (each μ E) t (packet g))

theorem out_deriv (ε : ℝ) (E g : C(X, ℂ)) (t : ℝ) : HasDerivAt (out E g) ((-Complex.I) • alone μ ε E (out E g t)) t := by
  let j : Pair μ →L[ℂ] World μ := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Pair μ)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ ℂ (Pair μ)
  have d := (j.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_deriv (each μ E) (packet g) t)
  refine d.congr_deriv ?_
  change WithLp.toLp 2 ((0 : ℂ), (-Complex.I) • each μ E (turn (each μ E) t (packet g))) = (-Complex.I) • WithLp.toLp 2 ((ε : ℂ) * 0, each μ E (turn (each μ E) t (packet g)))
  rw [mul_zero, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem light_sees (x : World μ) : inner ℂ (light : World μ) x = x.fst := by
  rw [WithLp.prod_inner_apply]
  change inner ℂ (1 : ℂ) x.fst + inner ℂ (0 : Pair μ) x.snd = _
  simp

theorem differ (ε : ℝ) (E : C(X, ℂ)) (k : Pair μ) (x : World μ) : (alone μ ε E + meet k - alone μ ε E) x = meet k x := by rw [add_sub_cancel_left]

theorem meet_size (E g : C(X, ℂ)) (k : Pair μ) (t : ℝ) : ‖meet k (out E g t)‖ = ‖inner ℂ k (turn (each μ E) t (packet g))‖ := by
  rw [meet_apply]
  change ‖WithLp.toLp 2 (inner ℂ k (turn (each μ E) t (packet g)), (0 : ℂ) • k)‖ = _
  rw [zero_smul, WithLp.norm_toLp_fst]

theorem only_light (ε : ℝ) (E : C(X, ℂ)) (k : Pair μ) (ξ : World μ) (h1 : inner ℂ (light : World μ) ξ = 0) (h2 : inner ℂ (light : World μ) ((alone μ ε E + meet k) ξ) = 0) :
    (alone μ ε E + meet k - alone μ ε E) ξ = 0 := by
  rw [light_sees] at h1 h2
  have e : ((alone μ ε E + meet k) ξ).fst = (ε : ℂ) * ξ.fst + inner ℂ k ξ.snd := rfl
  rw [e, h1, mul_zero, zero_add] at h2
  rw [differ, meet_apply, h1, h2, zero_smul]; rfl

/-- The same for any rates and any coupling, if the overlap of the two falls off as the square of the time. -/
theorem leaves_of (ε : ℝ) (E g : C(X, ℂ)) (real : ∀ q, star (E q) = E q) (k : Pair μ) {C : ℝ} (thin : ∀ t, 1 ≤ t → ‖inner ℂ k (turn (each μ E) t (packet g))‖ ≤ C / t ^ 2)
    (seen : inner ℂ k (turn (each μ E) 0 (packet g)) ≠ 0) :
    ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ (turn (alone μ ε E + meet k) s (light : World μ)) (out E g (s + t₀))) atTop (𝓝 c) := by
  have sa := alone_adjoint (μ := μ) ε E real
  have thin' : ∀ t, 1 ≤ t → ‖(alone μ ε E + meet k - alone μ ε E) (out E g t)‖ ≤ C / t ^ 2 := fun t ht => by rw [differ, meet_size]; exact thin t ht
  have seen' : (alone μ ε E + meet k - alone μ ε E) (out E g 0) ≠ 0 := by rw [differ, ← norm_ne_zero_iff, meet_size]; exact norm_ne_zero_iff.2 seen
  exact gets_away (sa.add (meet_adjoint k)) sa (out_deriv ε E g) thin' light (only_light ε E k) seen'

/-! ## Momenta along a line -/

/-- The momenta along a line. -/
abbrev Band (lo hi : ℝ) := Set.Icc lo hi

/-- All momenta alike. -/
def evenly (lo hi : ℝ) : Measure (Band lo hi) := Measure.comap Subtype.val volume

instance (lo hi : ℝ) : IsFiniteMeasure (evenly lo hi) := ⟨by
  rw [evenly, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top⟩

variable {lo hi : ℝ}

/-- What a function on the line is on the band. -/
def on (f : ℝ → ℂ) (cf : Continuous f) : C(Band lo hi, ℂ) := ⟨fun q => f q, cf.comp continuous_subtype_val⟩

/-- The overlap of a coupling with the free path of a packet is an integral over the packet. -/
theorem lap {E : ℝ → ℝ} (cE : Continuous fun q => (E q : ℂ)) {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) {g h : ℝ → ℂ} (cg : Continuous g) (ch : Continuous h)
    (inside : ∀ q, q ∉ Set.Ioo a b → g q = 0) (t : ℝ) :
    inner ℂ (packet (on h ch) : Pair (evenly lo hi)) (turn (each (evenly lo hi) (on (fun q => (E q : ℂ)) cE)) t (packet (on g cg))) = wave E a b (fun q => star (h q) * g q) t := by
  rw [L2.inner_def]
  have e : ∫ q, inner ℂ ((packet (on h ch) : Pair (evenly lo hi)) q) ((turn (each (evenly lo hi) (on (fun q => (E q : ℂ)) cE)) t (packet (on g cg)) : Pair (evenly lo hi)) q) ∂(evenly lo hi) =
      ∫ q : Band lo hi, (fun q : ℝ => star (h q) * g q * Complex.exp (((-t * E q : ℝ) : ℂ) * Complex.I)) q ∂(evenly lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [free_path (on (fun q => (E q : ℂ)) cE) (on g cg) t, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (evenly lo hi) (on h ch)] with q h1 h2
    rw [h1, packet, h2]
    change Complex.exp (-((t : ℂ) * (E q : ℂ)) * Complex.I) * g q * star (h q) = star (h q) * g q * Complex.exp (((-t * E q : ℝ) : ℂ) * Complex.I)
    rw [show ((-t * E q : ℝ) : ℂ) = -((t : ℂ) * (E q : ℂ)) by push_cast; ring, mul_assoc, mul_comm]
    ring
  rw [e, evenly, integral_subtype_comap measurableSet_Icc (fun q : ℝ => star (h q) * g q * Complex.exp (((-t * E q : ℝ) : ℂ) * Complex.I)), wave, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Set.Icc_subset_Icc hlo hhi) fun q hq => ?_
  rw [inside q fun k => hq.2 (Set.Ioo_subset_Icc_self k), mul_zero, zero_mul]

/-- **Two waves of light turn into a pair that leaves for good, in the whole pulse and to all orders.** The free path `out` of the pair is reached with an amplitude that goes to a number `c`, and `c` is not zero. -/
theorem light_leaves {E v : ℝ → ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (cE : Continuous fun q => (E q : ℂ)) (vs : ContDiff ℝ 2 v) {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) (up : ∀ q ∈ Set.Icc a b, 0 < v q)
    {g h : ℝ → ℂ} (gs : ContDiff ℝ 2 g) (hs : ContDiff ℝ 2 h) (inside : ∀ q, q ∉ Set.Ioo a b → g q = 0) (seen : ∫ q in a..b, star (h q) * g q ≠ 0) (ε : ℝ) :
    ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ
      (turn (alone _ ε (on (fun q => (E q : ℂ)) cE) + meet (packet (on h hs.continuous))) s (light : World (evenly lo hi)))
      (out (on (fun q => (E q : ℂ)) cE) (on g gs.continuous) (s + t₀))) atTop (𝓝 c) := by
  have smooth : ContDiff ℝ 2 fun q => star (h q) * g q := (Complex.conjCLE.contDiff.comp hs).mul gs
  have ga : g a = 0 := inside a (by simp)
  have gb : g b = 0 := inside b (by simp)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖wave E a b (fun q => star (h q) * g q) t‖ ≤ C / t ^ 2 := by
    have dG := fun q => (smooth.differentiable two_ne_zero q).hasDerivAt
    refine thin_twice rise vs hab up smooth (by simp [ga]) (by simp [gb]) ?_ ?_
    · refine (uniqueDiffWithinAt_Iic a).eq_deriv _ (dG a).hasDerivWithinAt ((hasDerivWithinAt_const a _ (0 : ℂ)).congr (fun q hq => ?_) (by simp [ga]))
      rw [inside q fun k => absurd k.1 (not_lt.2 hq), mul_zero]
    · refine (uniqueDiffWithinAt_Ici b).eq_deriv _ (dG b).hasDerivWithinAt ((hasDerivWithinAt_const b _ (0 : ℂ)).congr (fun q hq => ?_) (by simp [gb]))
      rw [inside q fun k => absurd k.2 (not_lt.2 hq), mul_zero]
  refine leaves_of ε _ _ (fun q => Complex.conj_ofReal _) _ (C := C) (fun t ht => ?_) ?_
  · rw [lap cE hlo hab hhi gs.continuous hs.continuous inside]; exact hC t ht
  · rw [lap cE hlo hab hhi gs.continuous hs.continuous inside]; simpa [wave] using seen

/-- The speed has as many derivatives as asked for. -/
theorem speed_smooth {m : ℝ} (hm : 0 < m) : ContDiff ℝ 2 (OpenRoom.speed m) := by
  have o : ContDiff ℝ 2 (SilentPair.omega m) := by
    rw [show SilentPair.omega m = fun q => Real.sqrt (OpenRoom.square m q) from funext (OpenRoom.axis_rate m)]
    refine ContDiff.sqrt ?_ fun q => (OpenRoom.square_pos hm q).ne'
    unfold OpenRoom.square; fun_prop
  unfold OpenRoom.speed
  refine ContDiff.div (by fun_prop) o fun q => ?_
  rw [OpenRoom.axis_rate]; exact (Real.sqrt_pos.2 (OpenRoom.square_pos hm q)).ne'

/-- **For the matter of `RootHop`**: the pair has the bill `2 E(q)`, for each mass above zero, and the packet any momenta between `0` and `π`. -/
theorem pair_leaves {m : ℝ} (hm : 0 < m) {a b : ℝ} (h0 : 0 < a) (hab : a ≤ b) (h1 : b < Real.pi) {g h : ℝ → ℂ} (gs : ContDiff ℝ 2 g) (hs : ContDiff ℝ 2 h)
    (inside : ∀ q, q ∉ Set.Ioo a b → g q = 0) (seen : ∫ q in a..b, star (h q) * g q ≠ 0) (ε : ℝ) :
    ∃ cE : Continuous fun q => ((2 * SilentPair.omega m q : ℝ) : ℂ), ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ
      (turn (alone _ ε (on _ cE) + meet (packet (on h hs.continuous))) s (light : World (evenly (-Real.pi) Real.pi))) (out (on _ cE) (on g gs.continuous) (s + t₀))) atTop (𝓝 c) := by
  have rise : ∀ q, HasDerivAt (fun q => 2 * SilentPair.omega m q) (2 * OpenRoom.speed m q) q := fun q => (OpenRoom.rate_deriv hm q).const_mul 2
  have c : Continuous fun q => ((2 * SilentPair.omega m q : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun q => (rise q).continuousAt)
  exact ⟨c, light_leaves rise c (contDiff_const.mul (speed_smooth hm)) (by linarith [Real.pi_pos]) hab h1.le (fun q hq => mul_pos two_pos (OpenRoom.faster hm (by linarith [hq.1]) (by linarith [hq.2]))) gs hs inside seen ε⟩

/-- **A decay does not come back.** One state that can end as two waves of light with the momenta `k` and `−k`. A part of it goes off as light for good. -/
theorem into_light {a b : ℝ} (h0 : 0 < a) (hab : a ≤ b) (h1 : b < Real.pi) {g h : ℝ → ℂ} (gs : ContDiff ℝ 2 g) (hs : ContDiff ℝ 2 h)
    (inside : ∀ q, q ∉ Set.Ioo a b → g q = 0) (seen : ∫ q in a..b, star (h q) * g q ≠ 0) (ε : ℝ) :
    ∃ cE : Continuous fun k => ((2 * OpenRoom.lightRate k : ℝ) : ℂ), ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ
      (turn (alone _ ε (on _ cE) + meet (packet (on h hs.continuous))) s (light : World (evenly (-Real.pi) Real.pi))) (out (on _ cE) (on g gs.continuous) (s + t₀))) atTop (𝓝 c) := by
  have rise : ∀ k, HasDerivAt (fun k => 2 * OpenRoom.lightRate k) (2 * (4 * Real.sqrt 2 * Real.cos (k / 4))) k := fun k => (OpenRoom.light_deriv k).const_mul 2
  have c : Continuous fun k => ((2 * OpenRoom.lightRate k : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun k => (rise k).continuousAt)
  refine ⟨c, light_leaves rise c (by fun_prop) (by linarith [Real.pi_pos]) hab h1.le (fun k hk => ?_) gs hs inside seen ε⟩
  have := Real.cos_pos_of_mem_Ioo (show k / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩)
  positivity

end Pair

end E8Transitions.OutForGood
