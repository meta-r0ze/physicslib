import E8Transitions.OutForGood
import E8Transitions.ShareLaw

/-!
# When do two records stay together?

A pair that moves parts for good (`OpenRoom.parts`). A slow pair may bind. This module says when, from the kept bill alone.

**Two that are free have a least bill**: what the two cost at rest, `2 m`. The pulse keeps the bill. So a pair with a mean bill below this can not go off as two free records.
* `ends_free_costs`: if a history ends as a free path, its mean bill is that of the free path.
* `stays`: **so with a mean bill below the least of two free ones, a history does not end as any free path.**

**What makes the bill of two lower?** It has to be a term that acts on both, since entanglement alone saves nothing (`PersistenceMechanics.JointParts.bill_adds`). The free sites give one. Each of the two takes a share of the sites where the other is, and the rest term needs a free site (`LoadedHop`).
* `saves`: with the depths `φ` that they have at each other's places the bill at rest is `(m + m') e^{−φ}`, less than `m + m'`, by `(m + m') φ/(1 + φ)` at least.
* `spread_wins`: to hold the two within the length `L` costs `A/L²` at most, and the saving goes as `B/L`. **So for a length that is large enough the saving wins, however small it is.** The same holds for two charges of opposite sign, with the field of a charge at rest (`E8Action.DipoleProbe`).

**So two records at rest, far from all others, have a state in which they do not part.** `spread_wins` asks two things: that the saving goes as one over the width, and the cost of holding as one over its square. `FieldOfOne` and `WidePair` prove them.

**Limits.** This does not say which state it is, how large the bill is, or that it does not turn into light. For two records of opposite charge it does (`OutForGood.into_light`), if the bill of the two is in the band of light.
-/

noncomputable section
namespace E8Transitions.StaysTogether
open Filter Topology OutForGood

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The mean bill of a state. -/
def bill (H : K →L[ℂ] K) (v : K) : ℂ := inner ℂ v (H v)

/-- **The pulse keeps the mean bill.** -/
theorem kept {H : K →L[ℂ] K} (h : IsSelfAdjoint H) (v : K) (t : ℝ) : bill H (turn H t v) = bill H v := by
  have c : H * turn H t = turn H t * H := by
    have a := (turn_deriv H t).unique (turn_deriv' H t)
    rw [mul_smul_comm, smul_mul_assoc] at a
    exact (smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) a).symm
  have e : H (turn H t v) = turn H t (H v) := congrArg (fun A : K →L[ℂ] K => A v) c
  rw [bill, e]
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary (turn_unitary h t) _ _

/-- **A history that ends as a free path has the bill of this path**, if the two bills differ less and less along it. `ψ` has the size `s` at each time, and each free state of the pair has at least `least` for each part of its size. -/
theorem ends_free_costs {H H₀ : K →L[ℂ] K} (h : IsSelfAdjoint H) {φ : K} {ψ : ℝ → K} {s least : ℝ} (ends : Tendsto (fun t => ‖turn H t φ - ψ t‖) atTop (𝓝 0)) (size : ∀ t, ‖ψ t‖ = s)
    (thin : Tendsto (fun t => ‖(H - H₀) (ψ t)‖) atTop (𝓝 0)) (free : ∀ t, least * ‖ψ t‖ ^ 2 ≤ (bill H₀ (ψ t)).re) : least * ‖φ‖ ^ 2 ≤ (bill H φ).re := by
  have norm : Tendsto (fun t => ‖ψ t‖) atTop (𝓝 ‖φ‖) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) ends)
    rw [← turn_norm h t φ, Real.norm_eq_abs, norm_sub_rev (turn H t φ)]
    exact abs_norm_sub_norm_le _ _
  have sz : s = ‖φ‖ := tendsto_nhds_unique (by simpa only [size] using tendsto_const_nhds) norm
  -- the difference of the two mean bills goes to zero
  have gap : Tendsto (fun t => ‖turn H t φ - ψ t‖ * (‖H‖ * ‖φ‖) + s * (‖H‖ * ‖turn H t φ - ψ t‖) + s * ‖(H - H₀) (ψ t)‖) atTop (𝓝 0) := by
    simpa using ((ends.mul_const (‖H‖ * ‖φ‖)).add ((ends.const_mul ‖H‖).const_mul s)).add (thin.const_mul s)
  have le : ∀ t, least * s ^ 2 ≤ (bill H φ).re + (‖turn H t φ - ψ t‖ * (‖H‖ * ‖φ‖) + s * (‖H‖ * ‖turn H t φ - ψ t‖) + s * ‖(H - H₀) (ψ t)‖) := fun t => by
    have e : bill H₀ (ψ t) = bill H φ - (inner ℂ (turn H t φ - ψ t) (H (turn H t φ)) + inner ℂ (ψ t) (H (turn H t φ - ψ t)) + inner ℂ (ψ t) ((H - H₀) (ψ t))) := by
      rw [← kept h φ t]
      simp only [bill, inner_sub_left, map_sub, inner_sub_right, sub_apply]; ring
    have a1 : ‖inner ℂ (turn H t φ - ψ t) (H (turn H t φ))‖ ≤ ‖turn H t φ - ψ t‖ * (‖H‖ * ‖φ‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa [turn_norm h] using H.le_opNorm (turn H t φ)
    have a2 : ‖inner ℂ (ψ t) (H (turn H t φ - ψ t))‖ ≤ s * (‖H‖ * ‖turn H t φ - ψ t‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [size]; exact mul_le_mul_of_nonneg_left (H.le_opNorm _) (by rw [← size t]; exact norm_nonneg _)
    have a3 : ‖inner ℂ (ψ t) ((H - H₀) (ψ t))‖ ≤ s * ‖(H - H₀) (ψ t)‖ := by
      refine (norm_inner_le_norm _ _).trans ?_; rw [size]
    have f := free t
    rw [size, e, Complex.sub_re, Complex.add_re, Complex.add_re] at f
    have b1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans a1)).1
    have b2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans a2)).1
    have b3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans a3)).1
    linarith
  have lim := gap.const_add (bill H φ).re
  rw [add_zero] at lim
  rw [← sz]
  exact ge_of_tendsto' lim le

/-- **Too little for two free ones: it does not part.** -/
theorem stays {H H₀ : K →L[ℂ] K} (h : IsSelfAdjoint H) {φ : K} {ψ : ℝ → K} {s least : ℝ} (low : (bill H φ).re < least * ‖φ‖ ^ 2) (size : ∀ t, ‖ψ t‖ = s)
    (thin : Tendsto (fun t => ‖(H - H₀) (ψ t)‖) atTop (𝓝 0)) (free : ∀ t, least * ‖ψ t‖ ^ 2 ≤ (bill H₀ (ψ t)).re) : ¬ Tendsto (fun t => ‖turn H t φ - ψ t‖) atTop (𝓝 0) :=
  fun ends => absurd (ends_free_costs h ends size thin free) (not_le.2 low)

/-- **What two save at rest**, at the depth `φ` that each has at the place of the other. -/
theorem saves {m m' φ : ℝ} (hm : 0 < m) (hm' : 0 < m') (h : 0 < φ) : (m + m') * φ / (1 + φ) ≤ (m + m') - (m + m') * Real.exp (-φ) := by
  have e : Real.exp (-φ) ≤ 1 / (1 + φ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp φ])
  have : (m + m') * φ / (1 + φ) = (m + m') * (1 - 1 / (1 + φ)) := by field_simp; ring
  rw [this]; nlinarith

/-- **A wide state wins.** -/
theorem spread_wins {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) : ∃ L₀ > 0, ∀ L, L₀ < L → A / L ^ 2 < B / L := by
  refine ⟨A / B + 1, by positivity, fun L hL => ?_⟩
  have p : 0 < L := by have : 0 ≤ A / B := by positivity
                       linarith
  rw [div_lt_div_iff₀ (by positivity) p]
  have : A < B * L := by rw [mul_comm]; exact (div_lt_iff₀ hB).1 (by linarith)
  nlinarith

end E8Transitions.StaysTogether
