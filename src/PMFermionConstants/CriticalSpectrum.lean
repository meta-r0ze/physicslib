import PMFermionConstants.CriticalLoop
import PMAction.LightSpectrum

/-!
# Critical-loop coefficient and the existing forward light spectrum

This adapter relates the generic determinant-response coefficient to the
critical forward nonzero singular energies. It does not select a perturbation
or eps. Event-mass ratios also require the common principal-branch reading.
The full finite-error estimate still requires the heavy-mode variation bound
in CriticalLoop.conditional_ratio_error_bound for the actual perturbed operator.

At fixed t=4 the determinant coefficient for m1*m3/(eps*m2^2) is strictly
less than one. Thus the proposed unit coefficient needs an additional large-t
approximation; it is not an exact fixed-t first-order identity.
-/
noncomputable section
namespace PMFermionConstants.CriticalSpectrum
open PMAction
open PMAction PMKAutomaton

/-- Match the explicit coefficient to the existing critical forward masses,
using their product invariant; no duplicate mass definition is introduced. -/
theorem coefficient_matches (t : ℝ) (ht : 0<t) :
    CriticalLoop.linearCoefficient t = t^6/
      ((LightSpectrum.plusSmall 1 t)^2*LightSpectrum.plusLarge 1 t) := by
 obtain ⟨ha,hab,hprod,_⟩ := LightSpectrum.plus_masses 1 t
 have hp : 0<LightSpectrum.plusProduct t := by unfold LightSpectrum.plusProduct; positivity
 have hpos : 0<LightSpectrum.plusSmall 1 t*LightSpectrum.plusLarge 1 t := by
  rw [hprod]
  simpa using hp
 have hapos : 0<LightSpectrum.plusSmall 1 t := by nlinarith
 have hbpos : 0<LightSpectrum.plusLarge 1 t := hapos.trans_le hab
 apply CriticalLoop.coefficient_from_heavy t _ _ hapos.ne' hbpos.ne'
 · simp [LightSpectrum.plusSmall,LightSpectrum.smallRoot,LightSpectrum.plusProduct,sq_abs,mul_assoc]
 · simpa [LightSpectrum.plusProduct] using hprod

theorem product_coefficient_four_lt_one :
    (4:ℝ)^6/(LightSpectrum.plusSmall 1 4)^3<1 := by
 have hs := Real.sq_sqrt (show (0:ℝ)≤82497 by norm_num)
 have hn := Real.sqrt_nonneg (82497:ℝ)
 have hr : (287:ℝ)<Real.sqrt 82497 := by nlinarith
 have hf : LightSpectrum.plusSmall 1 4=(Real.sqrt 82497-255)/2 := by
  norm_num [LightSpectrum.plusSmall,LightSpectrum.smallRoot,LightSpectrum.plusProduct]
 have ha : (16:ℝ)<LightSpectrum.plusSmall 1 4 := by rw [hf]; linarith
 have hp : 0<LightSpectrum.plusSmall 1 4 := by linarith
 apply (div_lt_one (pow_pos hp 3)).mpr
 have hx : 0<(LightSpectrum.plusSmall 1 4-16)*
     ((LightSpectrum.plusSmall 1 4)^2+16*LightSpectrum.plusSmall 1 4+256) := by positivity
 nlinarith

/-- A proposed unit coefficient for m1*m3 forces P=a^3 once the second
mass tends to a and the determinant product has leading coefficient P. -/
theorem unit_product_limit_requires_cube {ι : Type*} {F : Filter ι} [F.NeBot]
    (m1 m2 m3 eps : ι → ℝ) (a P : ℝ)
    (h2 : Filter.Tendsto m2 F (nhds a))
    (h13 : Filter.Tendsto (fun x => m1 x*m3 x/eps x) F (nhds (a^2)))
    (h123 : Filter.Tendsto (fun x => m1 x*m2 x*m3 x/eps x) F (nhds P)) : P=a^3 := by
 have hl := h2.mul h13
 have he : (fun x => m2 x*(m1 x*m3 x/eps x)) =
     (fun x => m1 x*m2 x*m3 x/eps x) := by funext x; ring
 rw [he] at hl
 have hu := tendsto_nhds_unique h123 hl
 simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hu

/-- The fixed-t=4 unit product coefficient is incompatible with the
critical mass and determinant limits. No measured masses enter this test. -/
theorem unit_product_limit_four_impossible {ι : Type*} {F : Filter ι} [F.NeBot]
    (m1 m2 m3 eps : ι → ℝ)
    (h2 : Filter.Tendsto m2 F (nhds (LightSpectrum.plusSmall 1 4)))
    (h123 : Filter.Tendsto (fun x => m1 x*m2 x*m3 x/eps x) F (nhds ((4:ℝ)^6))) :
    ¬ Filter.Tendsto (fun x => m1 x*m3 x/eps x) F
      (nhds ((LightSpectrum.plusSmall 1 4)^2)) := by
 intro h13
 have hc := unit_product_limit_requires_cube m1 m2 m3 eps _ _ h2 h13 h123
 have hn : (LightSpectrum.plusSmall 1 4)^3≠0 := by rw [←hc]; norm_num
 have hb := product_coefficient_four_lt_one
 rw [hc,div_self hn] at hb
 exact lt_irrefl _ hb

end PMFermionConstants.CriticalSpectrum
