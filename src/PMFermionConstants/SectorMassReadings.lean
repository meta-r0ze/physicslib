import PMFermionConstants.SectorCurrency
import PMConstants.SurfaceBudget

/-! The two readings concern the SAME canonical event mass. Consistency is an
input, not a fit: A's priced held execution must equal y times an event link
budget. Impedance inversion is on the branch 0<rho<=1; the reciprocal branch
has the same transmission. Tier limits below send the supplied coupling to
zero, not the discrete tier to infinity. No reflection mechanism is selected
by inverting a desired ratio. SurfaceBudget's existing comparison reflection
is far below the conjugate test; its free-gain extension fixes no such value. -/
noncomputable section
namespace PMFermionConstants.SectorCurrency
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values Matrix

/-- Named physical consistency of the two event readings, not an identity
between an arbitrary held-event footprint and an occupied eigenmode. -/
def MassConsistency (M_A y B : ℝ) : Prop := M_A=y*B

theorem consistent_coupling {M_A y B : ℝ} (h : MassConsistency M_A y B) (hB : 0<B) :
 y=M_A/B ∧ (y≤1 ↔ M_A≤B) := by
 change M_A=y*B at h
 constructor
 · rw [h]; field_simp
 · rw [h,mul_le_iff_le_one_left hB]

/-- The event total is canonical massEvents only with this mode admission. -/
def ModeLedgerIdentification (M_A phasePerTick : ℝ) : Prop :=
 M_A=OccupancyCost.massEvents phasePerTick

theorem same_mass {M_A y B phase : ℝ} (h : MassConsistency M_A y B)
 (hm : ModeLedgerIdentification M_A phase) : OccupancyCost.massEvents phase=y*B := by
 exact hm.symm.trans h

/-- Numerically stable rationalized inverse on the rho<=1 branch. -/
def impedanceRatio (t : ℝ) : ℝ := (t/(1+Real.sqrt (1-t^2)))^2

lemma root_data {t : ℝ} (ht : t^2≤1) :
 0≤Real.sqrt (1-t^2) ∧ Real.sqrt (1-t^2)≤1 ∧ (Real.sqrt (1-t^2))^2=1-t^2 := by
 have hs := Real.sq_sqrt (show 0≤1-t^2 by linarith)
 exact ⟨Real.sqrt_nonneg _,by nlinarith [Real.sqrt_nonneg (1-t^2),sq_nonneg t],hs⟩

theorem inverse_formula {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
 impedanceRatio t=((1-Real.sqrt (1-t^2))/t)^2 := by
 have hd := root_data (show t^2≤1 by nlinarith)
 have he : t/(1+Real.sqrt (1-t^2))=(1-Real.sqrt (1-t^2))/t := by
   apply (div_eq_div_iff (by linarith : 1+Real.sqrt (1-t^2)≠0) ht.ne').2
   nlinarith [hd.2.2]
 unfold impedanceRatio
 rw [he]

/-- Actual inversion of the positive-impedance transmission, not merely a
chosen parametrization of rho. The reciprocal branch remains ambiguous. -/
theorem invert_amplitude {rho : ℝ} (hr : 0<rho) (hr1 : rho≤1) :
 rho=impedanceRatio (MassInterface.amplitude rho 1) := by
 let t := MassInterface.amplitude rho 1
 have ht := MassInterface.amplitude_bounds hr (by norm_num : (0:ℝ)<1)
 have htsq := MassInterface.amplitude_sq hr (by norm_num : (0:ℝ)<1)
 have hd : 0<1+rho := by linarith
 have hn : 0≤(1-rho)/(1+rho) := div_nonneg (by linarith) hd.le
 have hs : Real.sqrt (1-t^2)=(1-rho)/(1+rho) := by
   apply (Real.sqrt_eq_iff_eq_sq (by nlinarith [ht.1,ht.2]) hn).2
   dsimp [t]
   rw [htsq]
   unfold PersistenceMechanics.ImpedanceMatching.transmission PersistenceMechanics.ImpedanceMatching.reflection
   ring
 have hq := Real.sq_sqrt hr.le
 have hqp : 0<Real.sqrt rho := Real.sqrt_pos.2 hr
 have he : (1-Real.sqrt (1-t^2))/t=Real.sqrt rho := by
   rw [hs]
   dsimp [t,MassInterface.amplitude]
   simp only [mul_one]
   field_simp
   nlinarith [hq]
 rw [inverse_formula ht.1 ht.2,he,hq]

theorem consistent_impedance {M_A y B rho : ℝ} (h : MassConsistency M_A y B)
 (hB : 0<B) (hr : 0<rho) (hr1 : rho≤1)
 (hy : MassInterface.CouplingReadout y rho 1) : rho=impedanceRatio (M_A/B) := by
 have he := invert_amplitude hr hr1
 change y=MassInterface.amplitude rho 1 at hy
 rw [←hy,(consistent_coupling h hB).1] at he
 exact he

/-- Explicit leading-order error; valid throughout 0<t<=1. -/
theorem impedance_ratio_error {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
 t^2/4≤ impedanceRatio t ∧ impedanceRatio t≤t^2/4+t^4 := by
 have hs := root_data (show t^2≤1 by nlinarith)
 let d := (1+Real.sqrt (1-t^2))^2
 have hd : 1≤d := by dsimp [d]; nlinarith [sq_nonneg (Real.sqrt (1-t^2))]
 have hd4 : d≤4 := by dsimp [d]; nlinarith
 have hgap : 4-d≤3*t^2 := by dsimp [d]; nlinarith
 have he : impedanceRatio t=t^2/d := by simp [impedanceRatio,d,div_pow]
 rw [he]
 constructor
 · exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) hd4
 · apply (div_le_iff₀ (by linarith : 0<d)).2
   have h1 := mul_nonneg (sq_nonneg t) (show 0≤3*t^2-(4-d) by linarith)
   have h2 := mul_nonneg (sq_nonneg (t^2)) (show 0≤d-1 by linarith)
   nlinarith [sq_nonneg t]

/-- The exact impedance argument for a symbolic tier leading term. The
budget, multiplicity and mode/held-cone admission remain physical inputs. -/
def tierImpedance (k B : ℝ) (n : ℕ) : ℝ := impedanceRatio (k*(Delta:ℝ)^n/B)

theorem tier_consistency {k B y rho : ℝ} (n : ℕ)
 (h : MassConsistency (k*(Delta:ℝ)^n) y B) (hB : 0<B)
 (hr : 0<rho) (hr1 : rho≤1) (hy : MassInterface.CouplingReadout y rho 1) :
 rho=tierImpedance k B n := consistent_impedance h hB hr hr1 hy

/-- Small-t tier-ratio bound; neither a large-tier extrapolation nor a claim
that every tier fits a fixed budget. D*t must remain on the amplitude branch. -/
theorem scaled_ratio_error {t D : ℝ} (ht : 0<t) (hD : 1≤D) (hDt : D*t≤1) :
 |impedanceRatio (D*t)/impedanceRatio t-D^2|≤4*D^2*(D^2+1)*t^2 := by
 have ht1 : t≤1 := by nlinarith
 have hDt0 : 0<D*t := mul_pos (by linarith) ht
 have ha := impedance_ratio_error ht ht1
 have hb := impedance_ratio_error hDt0 hDt
 have hap : 0< impedanceRatio t := by nlinarith [sq_pos_of_pos ht]
 rw [abs_le]
 constructor
 · have hlow := mul_le_mul_of_nonneg_left ha.1
       (show 0≤4*D^2*(D^2+1)*t^2 by positivity)
   have hau := mul_le_mul_of_nonneg_left ha.2 (sq_nonneg D)
   have hh : D^2-4*D^2*(D^2+1)*t^2≤ impedanceRatio (D*t)/impedanceRatio t := by
     apply (le_div_iff₀ hap).2
     nlinarith [sq_nonneg (D^2*t^2)]
   linarith
 · have hlow := mul_le_mul_of_nonneg_left ha.1
       (show 0≤4*D^2*(D^2+1)*t^2 by positivity)
   have hal := mul_le_mul_of_nonneg_left ha.1 (sq_nonneg D)
   have hh : impedanceRatio (D*t)/impedanceRatio t≤D^2+4*D^2*(D^2+1)*t^2 := by
     apply (div_le_iff₀ hap).2
     nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (t^2))]
   linarith

theorem tier_ratio_error {k B : ℝ} (n : ℕ)
 (ht : 0<k*(Delta:ℝ)^n/B) (hnext : (Delta:ℝ)*(k*(Delta:ℝ)^n/B)≤1) :
 |tierImpedance k B (n+1)/tierImpedance k B n-(Delta:ℝ)^2|≤
 4*(Delta:ℝ)^2*((Delta:ℝ)^2+1)*(k*(Delta:ℝ)^n/B)^2 := by
 have h := scaled_ratio_error ht (show (1:ℝ)≤Delta by norm_num [Delta_eq]) hnext
 have he : k*(Delta:ℝ)^(n+1)/B=(Delta:ℝ)*(k*(Delta:ℝ)^n/B) := by rw [pow_succ]; ring
 simpa only [tierImpedance,he] using h

/-- Fixed Delta and a vanishing supplied coupling, with a positive amplitude
branch throughout. The error above supplies an explicit convergence rate. -/
theorem tier_ratio_limit (t : ℕ → ℝ) (ht : ∀ j,0<t j)
 (hbranch : ∀ j,(Delta:ℝ)*t j≤1)
 (hz : Filter.Tendsto t Filter.atTop (nhds 0)) :
 Filter.Tendsto (fun j => impedanceRatio ((Delta:ℝ)*t j)/impedanceRatio (t j))
   Filter.atTop (nhds ((Delta:ℝ)^2)) := by
 apply (tendsto_iff_dist_tendsto_zero).2
 apply squeeze_zero (fun _ => dist_nonneg)
   (fun j => by simpa [Real.dist_eq] using
     scaled_ratio_error (ht j) (show (1:ℝ)≤Delta by norm_num [Delta_eq]) (hbranch j))
 have hh := (hz.pow 2).const_mul (4*(Delta:ℝ)^2*((Delta:ℝ)^2+1))
 simpa using hh

/-- A test condition on a RETURN factor, not a construction of a reflector. -/
def ConjugateTierTest (x : ℝ) : Prop := (1+x)/(1-x)=(Delta:ℝ)

theorem conjugate_tier_iff {x : ℝ} (hx : |x|<1) :
 ConjugateTierTest x ↔ x=((Delta:ℝ)-1)/((Delta:ℝ)+1) := by
 have hd : 0<1-x := by linarith [(abs_lt.1 hx).2]
 change (1+x)/(1-x)=(Delta:ℝ) ↔ _
 rw [div_eq_iff hd.ne']
 norm_num [Delta_eq]
 constructor <;> intro h <;> linarith

theorem conjugate_test_value : ((Delta:ℝ)-1)/((Delta:ℝ)+1)=21/22 := by
 norm_num [Delta_eq]

/-- Rescaling the light operator cannot lift its Economy kernel. -/
theorem multiplicative_kernel {n : Type*} [Fintype n] [DecidableEq n]
 (H : Matrix n n ℂ) (psi : n → ℂ) (h : H*ᵥpsi=0) (factor : ℂ) :
 (factor • H)*ᵥpsi=0 ∧
 (∀ time : ℝ,NormedSpace.exp ((-Complex.I*(time:ℂ)) • (factor • H))*ᵥpsi=psi) ∧
 OccupancyCost.massEvents (PMAction.AlignedRestPhase.eigenphase (1:ℂ))=0 := by
 have hk : (factor • H)*ᵥpsi=0 := by rw [Matrix.smul_mulVec,h,smul_zero]
 have hc := PMAction.MassCurrency.kernel_currency (factor • H) psi hk
 exact ⟨hk,hc.1,hc.2.1⟩

/-- The existing fixed comparison reflector does not supply the test factor.
This is a source audit, not permission to construct a new target reflector. -/
theorem existing_surface_not_test :
 PMConstants.SurfaceBudget.amplitude≠21/22 ∧
 PMConstants.SurfaceBudget.amplitude^2≠21/22 := by
 have h := PMConstants.SurfaceBudget.amplitude_bounds
 constructor <;> nlinarith

end PMFermionConstants.SectorCurrency
