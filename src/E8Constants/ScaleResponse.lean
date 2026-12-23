import E8Constants.ScaleConsistency

/-! Continuous scale homogeneity implies logarithmic response
(`scale_homogeneous_log`). The coefficient and any additional response
term require independent input.
-/

noncomputable section
namespace E8Constants.ScaleResponse
open E8Constants ElectroweakE8 CertifiedConstants

/-! ## Scale homogeneity forces logarithmic response -/

theorem scale_homogeneous_log (f : ℝ → ℝ)
    (hmul : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hcont : ContinuousOn f (Set.Ioi 0)) :
    ∀ x, 0 < x → f x = f (Real.exp 1) * Real.log x := by
  have h1 : f 1 = 0 := by
    have := hmul 1 1 one_pos one_pos; simp at this; linarith
  let g : ℝ →+ ℝ :=
    { toFun := fun t => f (Real.exp t)
      map_zero' := by simp [h1]
      map_add' := fun s t => by
        simp only [Real.exp_add]; exact hmul _ _ (Real.exp_pos s) (Real.exp_pos t) }
  have hg : Continuous g :=
    hcont.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)
  have hlin : ∀ t, g t = t * g 1 := by
    intro t
    have := (g.toRealLinearMap hg).map_smul t 1
    simpa [smul_eq_mul] using this
  intro x hx
  have := hlin (Real.log x)
  simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Real.exp_log hx] at this
  rw [this, mul_comm]

/-! ## The Z-pole coupling is not the interface coupling -/

def zpoleInverse (dα : ℝ) : ℝ := (1/E8Substrate.causalCoupling) * (1 - dα) - overhead
def zpoleFactor (dα : ℝ) : ℝ := (1/E8Substrate.causalCoupling) / zpoleInverse dα

lemma inv_alpha_bounds : (137.0359992 : ℝ) < 1/E8Substrate.causalCoupling ∧ 1/E8Substrate.causalCoupling < 137.0359993 := by
  have h := E8Substrate.geometricIndex_bounds
  have hi : 1/E8Substrate.causalCoupling = E8Substrate.geometricIndex := by simp [E8Substrate.causalCoupling]
  rw [hi]; constructor <;> linarith [h.1, h.2]

/-! ## An opposite-sign term is required -/

end E8Constants.ScaleResponse
