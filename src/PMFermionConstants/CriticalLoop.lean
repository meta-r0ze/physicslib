import PMAction.DetunedWire
import PersistenceMechanics.Pillars
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generation-loop criticality and its limits

The normalized loop gain is prod(kappa)/(-delta)^3; for delta nonzero,
det(delta*1+cyc kappa)=0 exactly at gain +1. The raw signed gain
prod(kappa)/delta^3 is its negative and is critical at -1. Thus the phrase
'gain = -(1-eps)' must specify the RAW convention. In the normalized
convention it is not near criticality at eps=0; wrong_sign_no_zero_mode is an
explicit counterexample. In the raw convention the determinant deficit is
exactly eps*delta^3. The directed real forward carrier path below reuses
DetunedWire and has determinant -eps*(1-eps)*t^6*k^6.

Spectral criticality does not by itself imply zero metric Margin or dissolution.
A critical loop point can be inside an admitted viable set with positive
infDist to its complement. critical_positive_margin is a counterexample to
the generic claim. To apply Pillars.fragility one must FIRST identify the
critical point with the boundary of the physical non-viable set. No such
identification, required deficit or positive eps is inferred here.

The explicit forward linear-response coefficient is recorded as a coefficient,
not a new definition of mass. At t=4 its certified interval is [0.05820,0.05821].
An exact determinant/product law alone does not prove a first-order singular
ratio expansion: the nonzero singular modes also vary. ratio_error_identity
exposes the remaining denominator. A physical operator perturbation, spectral
control and viable-boundary/noise law are still needed for a mass prediction.
No deficit is selected, and first-generation mass as a Margin effect remains
a candidate identification, not a consequence of determinant criticality.
-/
noncomputable section
namespace PMFermionConstants.CriticalLoop
open PMAction
open Matrix ReferenceWallRotation

/-- Normalized loop gain, critical at +1 when delta is nonzero. -/
def loopGain (delta : ℂ) (kappa : Fin 3 → ℂ) : ℂ :=
 kappa 0*kappa 1*kappa 2/(-delta)^3

/-- Raw signed loop gain, critical at -1. -/
def rawGain (delta : ℂ) (kappa : Fin 3 → ℂ) : ℂ :=
 kappa 0*kappa 1*kappa 2/delta^3

theorem gain_sign (delta : ℂ) (kappa : Fin 3 → ℂ) :
    loopGain delta kappa = -rawGain delta kappa := by
 unfold loopGain rawGain
 rw [show (-delta)^3= -delta^3 by ring, div_neg]

theorem critical_iff (delta : ℂ) (kappa : Fin 3 → ℂ) (hd : delta ≠ 0) :
    (X delta kappa).det=0 ↔ loopGain delta kappa=1 := by
 rw [det_X,loopGain,div_eq_iff (pow_ne_zero 3 (neg_ne_zero.mpr hd))]
 rw [one_mul, show (-delta)^3= -delta^3 by ring]
 constructor <;> intro h <;> linear_combination h

theorem deficit_determinant (delta : ℂ) (kappa : Fin 3 → ℂ) (eps : ℝ)
    (hd : delta ≠ 0) (hg : loopGain delta kappa=1-(eps:ℂ)) :
    (X delta kappa).det=(eps:ℂ)*delta^3 := by
 have h := (div_eq_iff (pow_ne_zero 3 (neg_ne_zero.mpr hd))).mp hg
 rw [det_X]
 rw [show (-delta)^3= -delta^3 by ring] at h
 linear_combination h

/-- The existing Economy resonance equation is exactly normalized criticality. -/
theorem economy_is_critical (delta : ℂ) (kappa : Fin 3 → ℂ) (hd : delta≠0)
    (he : delta^3= -(kappa 0*kappa 1*kappa 2)) : loopGain delta kappa=1 := by
 apply (critical_iff delta kappa hd).mp
 rw [det_X]
 linear_combination he

/-- Using the negative deficit in the NORMALIZED convention instead leaves
an order-one determinant at eps=0. The raw convention has the opposite sign. -/
theorem opposite_deficit_determinant (delta : ℂ) (kappa : Fin 3 → ℂ) (eps : ℝ)
    (hd : delta≠0) (hg : loopGain delta kappa= -(1-(eps:ℂ))) :
    (X delta kappa).det=((2-eps:ℝ):ℂ)*delta^3 := by
 apply deficit_determinant delta kappa (2-eps) hd
 rw [hg]
 push_cast
 ring

theorem raw_deficit_determinant (delta : ℂ) (kappa : Fin 3 → ℂ) (eps : ℝ)
    (hd : delta ≠ 0) (hg : rawGain delta kappa= -(1-(eps:ℂ))) :
    (X delta kappa).det=(eps:ℂ)*delta^3 := by
 apply deficit_determinant delta kappa eps hd
 rw [gain_sign,hg,neg_neg]

/-- The zero-detuning case cannot be tested with a divided loop gain. -/
theorem zero_detuning_critical (kappa : Fin 3 → ℂ) :
    (X 0 kappa).det=0 ↔ kappa 0*kappa 1*kappa 2=0 := by simp [det_X]

theorem wrong_sign_no_zero_mode :
    loopGain 1 (fun _ => 1) = -1 ∧ (X 1 (fun _ => 1)).det=2 ∧
    ¬ (∃ v : Fin 3 → ℂ, v≠0 ∧ X 1 (fun _ => 1)*ᵥ v=0) := by
 refine ⟨by norm_num [loopGain], by norm_num [det_X], ?_⟩
 rw [Matrix.exists_mulVec_eq_zero_iff]
 norm_num [det_X]

/-- Criticality can lie in the interior of a viable set. Choosing a
non-viable set is necessary before invoking metric fragility. -/
theorem critical_positive_margin :
    (X (-1) (fun _ => 1)).det=0 ∧
      0<Metric.infDist (-1:ℝ) (Set.Ioo (-2:ℝ) 0)ᶜ := by
 constructor
 · norm_num [det_X]
 · apply (PersistenceMechanics.Pillars.margin_iff (Set.Ioo (-2:ℝ) 0) (-1)
     ⟨1,by norm_num⟩).mp
   refine ⟨1,by norm_num,?_⟩
   intro d hd
   have h : |d|<1 := by simpa using hd
   have hh := abs_lt.mp h
   constructor <;> linarith

/-- A specified real forward deficit path, not selection of eps. Both small
carriers remain k and the heavy carrier is (1-eps)*t^3*k at fixed flip -t*k. -/
def forwardDeficit (k t eps : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
 DetunedWire.detunedWireOperator (-((t*k:ℝ):ℂ))
   ![(((1-eps)*t^3*k:ℝ):ℂ),(k:ℂ),(k:ℂ)]
   ![(((1-eps)*t^3*k:ℝ):ℂ),(k:ℂ),(k:ℂ)]

theorem forward_deficit_det (k t eps : ℝ) :
    (forwardDeficit k t eps).det = -((eps*(1-eps)*t^6*k^6:ℝ):ℂ) := by
 rw [forwardDeficit,DetunedWire.det_detunedWireOperator]
 simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
 push_cast
 ring

/-- A strictly interior forward deficit lifts the zero determinant in this
specified real carrier path; it does not select a physical deficit. -/
theorem forward_deficit_nonsingular (k t eps : ℝ) (hk : 0<k) (ht : 0<t)
    (he : 0<eps) (he1 : eps<1) : (forwardDeficit k t eps).det≠0 := by
 have hp : 0<eps*(1-eps)*t^6*k^6 := by positivity
 rw [forward_deficit_det]
 apply neg_ne_zero.mpr
 exact_mod_cast hp.ne'

/-- A nonzero normalized deficit removes the exact zero eigenvalue. This
is algebraic lifting, not a theorem requiring the deficit for persistence. -/
theorem deficit_nonsingular (delta : ℂ) (kappa : Fin 3 → ℂ) (eps : ℝ)
    (hd : delta≠0) (he : eps≠0) (hg : loopGain delta kappa=1-(eps:ℂ)) :
    (X delta kappa).det≠0 := by
 rw [deficit_determinant delta kappa eps hd hg]
 exact mul_ne_zero (by exact_mod_cast he) (pow_ne_zero _ hd)

/-- Explicit coefficient from the critical forward nonzero-mode invariants.
A coefficient is not by itself a proved singular-spectrum expansion. -/
def linearCoefficient (t : ℝ) : ℝ :=
 2*t^4/((t^4+t^2+1)*(Real.sqrt ((t^4-1)^2+4*t^2*(t^4+t^2+1))-|t^4-1|))

theorem coefficient_four :
    (0.05820:ℝ)<linearCoefficient 4 ∧ linearCoefficient 4<(0.05821:ℝ) := by
 have hs := Real.sq_sqrt (show (0:ℝ)≤82497 by norm_num)
 have hn := Real.sqrt_nonneg (82497:ℝ)
 have hl : (287.2229:ℝ)<Real.sqrt 82497 := by nlinarith
 have hu : Real.sqrt 82497<(287.2230:ℝ) := by nlinarith
 have hd : 0<273*(Real.sqrt (82497:ℝ)-255) := by linarith
 have hf : linearCoefficient 4=512/(273*(Real.sqrt 82497-255)) := by
  norm_num [linearCoefficient]
 rw [hf]
 constructor
 · apply (lt_div_iff₀ hd).mpr
   nlinarith
 · apply (div_lt_iff₀ hd).mpr
   nlinarith

/-- Exact first-order remainder identity. Product control supplies P, but
an O(eps^2) bound still needs quantitative control of the heavy denominator. -/
theorem ratio_error_identity (m1 m2 m3 eps P D0 : ℝ)
    (h2 : m2≠0) (h3 : m3≠0) (h0 : D0≠0)
    (hp : m1*m2*m3=eps*(1-eps)*P) :
    m1/m2-eps*(P/D0) =
      eps*P*((1-eps)*D0-m2^2*m3)/(m2^2*m3*D0) := by
 field_simp
 linear_combination D0*hp

/-- Finite quadratic ratio error under an explicit heavy-denominator bound.
The spectral bound hvariation is an obligation for an admitted perturbation,
not an assumed universal property of loop gain alone. -/
theorem conditional_ratio_error_bound (eps P D D0 L : ℝ)
    (he : 0≤eps) (hP : 0≤P) (h0 : 0<D0) (hL : 0≤L)
    (hlower : D0/2≤D) (hvariation : |D-D0|≤L*eps) :
    |eps*(1-eps)*P/D-eps*(P/D0)|≤(2*P*(L+D0)/D0^2)*eps^2 := by
 have hd : 0<D := lt_of_lt_of_le (half_pos h0) hlower
 have hden : 0<D*D0 := mul_pos hd h0
 have hid : eps*(1-eps)*P/D-eps*(P/D0)=
     eps*P*((D0-D)-eps*D0)/(D*D0) := by field_simp; ring
 rw [hid,abs_div,abs_mul,abs_of_nonneg (mul_nonneg he hP),abs_of_pos hden]
 have hm : |(D0-D)-eps*D0|≤(L+D0)*eps := by
  calc
   |(D0-D)-eps*D0| ≤ |D0-D|+|eps*D0| := abs_sub _ _
   _ = |D-D0|+eps*D0 := by rw [abs_sub_comm,abs_mul,abs_of_nonneg he,abs_of_pos h0]
   _ ≤ L*eps+eps*D0 := by linarith
   _ = (L+D0)*eps := by ring
 have hn := mul_le_mul_of_nonneg_left hm (mul_nonneg he hP)
 have hdl : D0^2/2≤D*D0 := by nlinarith
 have hc : 0≤(2*P*(L+D0)/D0^2)*eps^2 := by positivity
 have hscale := mul_le_mul_of_nonneg_left hdl hc
 apply (div_le_iff₀ hden).mpr
 have heq : eps*P*((L+D0)*eps)=
     ((2*P*(L+D0)/D0^2)*eps^2)*(D0^2/2) := by field_simp
 exact hn.trans (heq.trans_le hscale)

/-- Algebraic match to the two critical nonzero singular modes a,b. -/
theorem coefficient_from_heavy (t a b : ℝ) (ha : a≠0) (hb : b≠0)
    (hform : a=(Real.sqrt ((t^4-1)^2+4*t^2*(t^4+t^2+1))-|t^4-1|)/2)
    (hprod : a*b=t^2*(t^4+t^2+1)) : linearCoefficient t=t^6/(a^2*b) := by
 have hF : 0<t^4+t^2+1 := by positivity
 have hs : Real.sqrt ((t^4-1)^2+4*t^2*(t^4+t^2+1))-|t^4-1|=2*a := by linarith
 unfold linearCoefficient
 rw [hs]
 field_simp
 linear_combination t^4*hprod

end PMFermionConstants.CriticalLoop
