import PMFermionConstants.MassInterfaceTransmission
import PMKAutomaton.GradedWalls
import PMKAutomaton.WallBridge
import PMConstants.SectorLinks
import Mathlib.Analysis.SpecificLimits.Normed

/-! Coherent real zero-phase cavity series. The return factor is an amplitude;
a reflected-load/price ratio is a DIFFERENT quantity. Small interface
transmissions do not imply a small round-trip factor: resonance is a counterexample.
The graded-wall Hamiltonian and detuning-cost readout are named identifications.
Gauge conjugation of a real coefficient does not negate it; impedance reversal
does. Relating the two is explicitly a hypothesis for test, not a charge theorem. -/
noncomputable section
namespace PMFermionConstants.MassInterface
open PMElementaryParticles
open PersistenceMechanics ImpedanceMatching

/-- Zero extra propagation phase and coherent repeated bounces are the model. -/
def cavity (t1 t2 x : ℝ) : ℝ := t1*t2/(1-x)

theorem coherent_bounces (t1 t2 x : ℝ) (hx : |x|<1) :
 HasSum (fun n : ℕ => t1*t2*x^n) (cavity t1 t2 x) := by
 simpa [cavity,div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hx).mul_left (t1*t2)

theorem bounce_tsum (t1 t2 x : ℝ) (hx : |x|<1) :
 (∑' n : ℕ,t1*t2*x^n)=t1*t2/(1-x) := (coherent_bounces t1 t2 x hx).tsum_eq

/-- Per-return AMPLITUDE retention can be included as a weight. Its relation
to a survival probability and physical round-trip time is a separate input. -/
theorem retained_bounces (t1 t2 x weight : ℝ) (hw : 0≤weight) (hw1 : weight≤1)
 (hx : |x|<1) : HasSum (fun n : ℕ => t1*t2*(weight*x)^n) (cavity t1 t2 (weight*x)) := by
 apply coherent_bounces
 rw [abs_mul,abs_of_nonneg hw]
 have hh : weight*|x|≤|x| := by nlinarith [abs_nonneg x]
 exact hh.trans_lt hx

theorem per_leg_series (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
 (∑' n : ℕ,a^(n+1))=a/(1-a) := by
 have hh := (hasSum_geometric_of_abs_lt_one (r := a) (by rw [abs_of_nonneg ha]; exact ha1)).mul_left a
 simpa [pow_succ,mul_comm,div_eq_mul_inv] using hh.tsum_eq

theorem L_leg_series (L : ℕ) (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
 (∑ _ : Fin L,∑' n : ℕ,a^(n+1))=(L:ℝ)*a/(1-a) := by
 rw [per_leg_series a ha ha1]
 simp [mul_div_assoc]

/-- Optional per-leg geometric-price identification. This does not identify a
return amplitude, squared reflection or physical leg count with that price. -/
def SubstrateLegIdentification (a : ℝ) : Prop := a=PMSubstrate.causalCoupling

theorem substrate_leg_admissible {a : ℝ} (h : SubstrateLegIdentification a) : 0<a ∧ a<1 := by
 change a=PMSubstrate.causalCoupling at h
 rw [h]
 exact PMSubstrate.causalCoupling_bounds

/-- Quantitative product approximation requires SMALL RETURN FACTOR, not
small t1,t2. No q is selected here. -/
theorem weak_return_error (t1 t2 x q : ℝ) (hq : 0≤q) (hq1 : q<1) (hx : |x|≤q) :
 |cavity t1 t2 x-t1*t2|≤|t1*t2| * q/(1-q) := by
 have hx1 : x<1 := lt_of_le_of_lt (le_trans (le_abs_self x) hx) hq1
 have hd : 0<1-x := by linarith
 have he : cavity t1 t2 x-t1*t2=(t1*t2)*x/(1-x) := by
   unfold cavity
   field_simp [hd.ne']
   ring
 rw [he,abs_div,abs_mul,abs_of_pos hd]
 apply (div_le_div_iff₀ hd (by linarith : 0<1-q)).2
 have hm : |t1*t2| * |x|≤|t1*t2| * q := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
 have hd' : 1-q≤1-x := by linarith [le_abs_self x]
 have hscale := mul_le_mul_of_nonneg_right hm (show 0≤1-q by linarith)
 have hden := mul_le_mul_of_nonneg_left hd' (mul_nonneg (abs_nonneg (t1*t2)) hq)
 nlinarith

/-- Lossless interface normalization bounds the coherent cavity gain. It
does not select an occupied mode or price a coordination schedule. -/
theorem passive_cavity (t1 t2 r1 r2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
 (hn1 : t1^2+r1^2=1) (hn2 : t2^2+r2^2=1) (hx : |r1*r2|<1) :
 0<cavity t1 t2 (r1*r2) ∧ cavity t1 t2 (r1*r2)≤1 := by
 have hd : 0<1-r1*r2 := by linarith [(abs_lt.1 hx).2]
 have he : (1-r1*r2)^2-(t1*t2)^2=(r1-r2)^2 := by
   rw [mul_pow,show t1^2=1-r1^2 by linarith,show t2^2=1-r2^2 by linarith]
   ring
 refine ⟨div_pos (mul_pos ht1 ht2) hd,(div_le_one hd).2 ?_⟩
 nlinarith [sq_nonneg (r1-r2),mul_pos ht1 ht2]

/-- Symbolic resonant family: two small identical interface transmissions
can sum to UNIT amplitude. No small-transmission suppression theorem follows. -/
theorem resonant_family (epsilon : ℝ) (he : 0<epsilon) (he1 : epsilon≤1) :
 ∃ s l : ℝ,0<s ∧ 0<l ∧ amplitude s l=epsilon ∧
 cavity (amplitude s l) (amplitude s l) (reflection s l*reflection s l)=1 := by
 obtain ⟨s,l,hs,hl,ha⟩ := realize_coupling epsilon he he1
 refine ⟨s,l,hs,hl,ha,?_⟩
 have hsq := amplitude_sq hs hl
 have ht := (transmission_bounds hs hl).1
 unfold cavity
 rw [show amplitude s l*amplitude s l=transmission s l by simpa only [pow_two] using hsq,
   show 1-reflection s l*reflection s l=transmission s l by simp only [transmission,pow_two]]
 exact div_self ht.ne'

theorem reflection_exchange (s l : ℝ) : reflection l s= -reflection s l := by
 unfold reflection
 ring

theorem amplitude_exchange (s l : ℝ) : amplitude l s=amplitude s l := by
 unfold amplitude
 rw [mul_comm l s,add_comm l s]

theorem transmission_exchange (s l : ℝ) : transmission l s=transmission s l := by
 rw [transmission,reflection_exchange,neg_sq]
 rfl

/-- ONE impedance reversal flips the round-trip sign; both reversals cancel.
It is not yet a statement about gauge-conjugating the scalar link. -/
theorem one_interface_reversed (s1 l1 s2 l2 : ℝ) :
 cavity (amplitude l1 s1) (amplitude s2 l2) (reflection l1 s1*reflection s2 l2)=
 amplitude s1 l1*amplitude s2 l2/(1+reflection s1 l1*reflection s2 l2) := by
 rw [amplitude_exchange,reflection_exchange]
 simp [cavity]

theorem orientation_difference (t1 t2 x : ℝ) (hx : |x|<1) :
 cavity t1 t2 x-cavity t1 t2 (-x)=2*t1*t2*x/(1-x^2) := by
 have h := abs_lt.1 hx
 have hm : 0<1-x := by linarith
 have hp : 0<1+x := by linarith
 have hq : 1-x^2≠0 := by nlinarith [mul_pos hm hp]
 unfold cavity
 simp only [sub_neg_eq_add]
 field_simp [hm.ne',hp.ne',hq]
 ring

/-- In the same positive-impedance family, ONE reversed interface instead
gives epsilon^2/(2-epsilon^2). The factor is derived, not a coupling target. -/
theorem opposite_resonant_family (epsilon : ℝ) (he : 0<epsilon) (he1 : epsilon≤1) :
 ∃ s l : ℝ,0<s ∧ 0<l ∧ amplitude s l=epsilon ∧
 cavity (amplitude s l) (amplitude s l) (-(reflection s l*reflection s l))=
 epsilon^2/(2-epsilon^2) := by
 obtain ⟨s,l,hs,hl,ha⟩ := realize_coupling epsilon he he1
 refine ⟨s,l,hs,hl,ha,?_⟩
 have hsq := amplitude_sq hs hl
 rw [ha,transmission] at hsq
 have hr : reflection s l*reflection s l=1-epsilon^2 := by nlinarith [hsq]
 unfold cavity
 rw [ha,hr]
 congr 1 <;> ring

/-- Real complex conjugation does NOT supply the impedance sign reversal. -/
theorem real_conjugation_not_reversal (r : ℝ) :
 star (r:ℂ)=(r:ℂ) ∧ (star (r:ℂ)= -(r:ℂ) ↔ r=0) := by
 constructor
 · simp
 · simp only [Complex.star_def,Complex.conj_ofReal]
   constructor
   · intro h; have h' := congrArg Complex.re h; simp at h'; linarith
   · rintro rfl; simp

/-- [Named unit-hop/cutoff Hamiltonian identification] No physical hop-rate
normalization or scalar impedance is derived from
these blocks or from the E8 root-family stabilizers. -/
def TwoWallIdentification (generator : Matrix PMAction.ConcreteFermion.Sites PMAction.ConcreteFermion.Sites ℂ)
 (delta : ℝ) : Prop := generator=PMAction.ConcreteFermion.hamiltonian 0 delta

/-- [Hypothesis for test] The scalar cavity readout prices detuning COST,
not detuning amplitude. This is independent of the graded covariance theorem. -/
def DetuningCostIdentification (delta effectiveCoupling linkScale : ℝ) : Prop :=
 delta^2=effectiveCoupling*linkScale

theorem named_wall_readout (delta effectiveCoupling linkScale : ℝ)
 (h : DetuningCostIdentification delta effectiveCoupling linkScale) :
 PMAction.DetuningGap.lightGap delta*(PMAction.DetuningGap.lightGap delta+1)=effectiveCoupling*linkScale ∧
 |PMAction.DetuningGap.lightGap delta-effectiveCoupling*linkScale|≤(effectiveCoupling*linkScale)^2 := by
 change delta^2=effectiveCoupling*linkScale at h
 constructor
 · rw [PMAction.DetuningGap.gap_relation,h]
 · have he := PMAction.WallRest.light_quartic_error delta
   rw [show delta^4=(delta^2)^2 by ring,h] at he
   exact he

/-- Keep the existing WallBridge hop scale symbolic when leaving cutoff
units. No physical rate is chosen to normalize the spectral relation. -/
theorem scaled_wall_relation (rate delta : ℝ) (hr : 0<rate) :
 (rate*PMAction.DetuningGap.lightGap (delta/rate))*
   (rate*PMAction.DetuningGap.lightGap (delta/rate)+rate)=delta^2 := by
 calc
  _ = rate^2*(PMAction.DetuningGap.lightGap (delta/rate)*
      (PMAction.DetuningGap.lightGap (delta/rate)+1)) := by ring
  _ = rate^2*(delta/rate)^2 := by rw [PMAction.DetuningGap.gap_relation]
  _ = delta^2 := by field_simp [hr.ne']

/-- The named wall generator inherits KA's existing graded symmetry. It
still supplies no map from its matrix coefficients to scalar impedances. -/
theorem named_wall_covariance {generator : Matrix PMAction.ConcreteFermion.Sites PMAction.ConcreteFermion.Sites ℂ}
 {delta : ℝ} (h : TwoWallIdentification generator delta)
 (p : PMKAutomaton.AlignedSpinLift.PositiveCover) :
 (PMKAutomaton.AlignedSpinLift.gradedDoubled p).val*generator=
 generator*(PMKAutomaton.AlignedSpinLift.gradedDoubled p).val := by
 change generator=PMAction.ConcreteFermion.hamiltonian 0 delta at h
 rw [h]
 exact PMKAutomaton.GradedWalls.rest_covariant p delta

/-- [Hypothesis for test] SectorLinks' conjugate charge reverses ONE effective
impedance orientation. SectorLinks proves only the charge pattern, not this. -/
def ConjugateOrientationTest (up down t1 t2 x : ℝ) : Prop :=
 down=cavity t1 t2 x ∧ up=cavity t1 t2 (-x)

theorem charge_pattern_and_test (Y : PMConstants.Hypercharge.Charges) (hcharge : ℚ)
 (hY : PMConstants.Hypercharge.Yukawa Y hcharge) (up down t1 t2 x : ℝ)
 (ht : ConjugateOrientationTest up down t1 t2 x) (hx : |x|<1) :
 PMConstants.SectorLinks.hops Y=(hcharge,-hcharge,-hcharge,hcharge) ∧
 down-up=2*t1*t2*x/(1-x^2) := by
 refine ⟨(PMConstants.SectorLinks.links_iff_yukawa Y hcharge).2 hY,?_⟩
 change down=cavity t1 t2 x ∧ up=cavity t1 t2 (-x) at ht
 rw [ht.1,ht.2]
 exact orientation_difference t1 t2 x hx

end PMFermionConstants.MassInterface
