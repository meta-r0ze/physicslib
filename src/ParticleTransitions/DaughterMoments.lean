import ParticleTransitions.MassiveWidth
import ParticleTransitions.DaughterCorrection

noncomputable section
namespace ParticleTransitions.DaughterMoments
open Real MeasureTheory Set
open scoped Interval

/-- Dalitz reduction of tools/w_factor_check.py. x is the squared transfer
in parent units. Integrate the contact weight (x−r+u)(1−x−u) over u first. -/
def span (r x : ℝ) := (x-r)*(1-x)/x
def weight (r x : ℝ) :=
  (x-r)*(1-x)*span r x + (1-x-(x-r))*span r x^2/2 - span r x^3/3

/-- First transverse moment of the normalized contact distribution. -/
def moment (r : ℝ) :=
  (∫ x in r..1, x * weight r x) / (∫ x in r..1, weight r x)

/-- Destructive interference less the longitudinal square, at ε = m²/MW². -/
def loss (r ε : ℝ) :=
  (r*ε*(∫ x in r..1, span r x^2/2) -
   r*ε^2/4*(∫ x in r..1, (x-r)*(1-x)*span r x)) / (∫ x in r..1, weight r x)

set_option maxHeartbeats 1200000 in
theorem normalization {r : ℝ} (hr : 0 < r) (h : r < 1) :
    (∫ x in r..1, weight r x) =
      MassiveWidth.phase r / 12 := by
  have hn : ∀ x ∈ uIcc r 1, x ≠ 0 := by
    rw [Set.uIcc_of_le h.le]
    exact fun x hx => (hr.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc r 1, HasDerivAt (fun x : ℝ =>
      (-r^3/6)*(x^2)⁻¹ + ((r^3+r^2)/2)*x⁻¹ + (r^2)*log x + (r^3/6-r^2/2-r/2+1/6)*x + (r/2)*x^2 + (-(r+1)/6)*x^3 + (1/12)*x^4) (weight r x) x := by
    intro x hm
    have hx := hn x hm
    convert (((((((((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).const_mul (-r^3/6)).add
      (((hasDerivAt_id' x).inv hx).const_mul ((r^3+r^2)/2))).add
      ((Real.hasDerivAt_log hx).const_mul (r^2))).add
      ((hasDerivAt_id' x).const_mul (r^3/6-r^2/2-r/2+1/6))).add
      ((hasDerivAt_pow 2 x).const_mul (r/2))).add
      ((hasDerivAt_pow 3 x).const_mul (-(r+1)/6))).add
      ((hasDerivAt_pow 4 x).const_mul (1/12))) using 1
    · simp only [weight, span]
      field_simp
      ring
  have hc : ContinuousOn (fun x : ℝ => weight r x) (uIcc r 1) := by
    simp only [weight, span]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num [MassiveWidth.phase]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem weighted {r : ℝ} (hr : 0 < r) (h : r < 1) :
    (∫ x in r..1, x * weight r x) =
      1/40-r/24+r^2-r^3+r^4/24-r^5/40+(r^2+r^3)*log r/2 := by
  have hn : ∀ x ∈ uIcc r 1, x ≠ 0 := by
    rw [Set.uIcc_of_le h.le]
    exact fun x hx => (hr.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc r 1, HasDerivAt (fun x : ℝ =>
      (-r^3/3)*x⁻¹ + (-(r^3+r^2)/2)*log x + (r^2)*x + (r^3/12-r^2/4-r/4+1/12)*x^2 + (r/3)*x^3 + (-(r+1)/8)*x^4 + (1/15)*x^5) (x * weight r x) x := by
    intro x hm
    have hx := hn x hm
    convert (((((((((hasDerivAt_id' x).inv hx).const_mul (-r^3/3)).add
      ((Real.hasDerivAt_log hx).const_mul (-(r^3+r^2)/2))).add
      ((hasDerivAt_id' x).const_mul (r^2))).add
      ((hasDerivAt_pow 2 x).const_mul (r^3/12-r^2/4-r/4+1/12))).add
      ((hasDerivAt_pow 3 x).const_mul (r/3))).add
      ((hasDerivAt_pow 4 x).const_mul (-(r+1)/8))).add
      ((hasDerivAt_pow 5 x).const_mul (1/15))) using 1
    · simp only [weight, span]
      field_simp
      ring
  have hc : ContinuousOn (fun x : ℝ => x * weight r x) (uIcc r 1) := by
    simp only [weight, span]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num [MassiveWidth.phase]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem interference {r : ℝ} (hr : 0 < r) (h : r < 1) :
    (∫ x in r..1, span r x^2/2) =
      1/6+3*r/2-3*r^2/2-r^3/6+(r+r^2)*log r := by
  have hn : ∀ x ∈ uIcc r 1, x ≠ 0 := by
    rw [Set.uIcc_of_le h.le]
    exact fun x hx => (hr.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc r 1, HasDerivAt (fun x : ℝ =>
      (-r^2/2)*x⁻¹ + (-(r^2+r))*log x + (r^2/2+2*r+1/2)*x + (-(r+1)/2)*x^2 + (1/6)*x^3) (span r x^2/2) x := by
    intro x hm
    have hx := hn x hm
    convert (((((((hasDerivAt_id' x).inv hx).const_mul (-r^2/2)).add
      ((Real.hasDerivAt_log hx).const_mul (-(r^2+r)))).add
      ((hasDerivAt_id' x).const_mul (r^2/2+2*r+1/2))).add
      ((hasDerivAt_pow 2 x).const_mul (-(r+1)/2))).add
      ((hasDerivAt_pow 3 x).const_mul (1/6))) using 1
    · simp only [span]
      field_simp
      ring
  have hc : ContinuousOn (fun x : ℝ => span r x^2/2) (uIcc r 1) := by
    simp only [span]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num [MassiveWidth.phase]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem square {r : ℝ} (hr : 0 < r) (h : r < 1) :
    (∫ x in r..1, (x-r)*(1-x)*span r x) =
      MassiveWidth.phase r / 12 := by
  have hn : ∀ x ∈ uIcc r 1, x ≠ 0 := by
    rw [Set.uIcc_of_le h.le]
    exact fun x hx => (hr.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc r 1, HasDerivAt (fun x : ℝ =>
      (r^2)*log x + (-2*r^2-2*r)*x + (r^2/2+2*r+1/2)*x^2 + (-2*(r+1)/3)*x^3 + (1/4)*x^4) ((x-r)*(1-x)*span r x) x := by
    intro x hm
    have hx := hn x hm
    convert ((((((Real.hasDerivAt_log hx).const_mul (r^2)).add
      ((hasDerivAt_id' x).const_mul (-2*r^2-2*r))).add
      ((hasDerivAt_pow 2 x).const_mul (r^2/2+2*r+1/2))).add
      ((hasDerivAt_pow 3 x).const_mul (-2*(r+1)/3))).add
      ((hasDerivAt_pow 4 x).const_mul (1/4))) using 1
    · simp only [span]
      field_simp
      ring
  have hc : ContinuousOn (fun x : ℝ => (x-r)*(1-x)*span r x) (uIcc r 1) := by
    simp only [span]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num [MassiveWidth.phase]
  field_simp
  ring

/-- Direct interval evaluation using the invariant phase-space denominator. -/
theorem moment_bounds {r : ℝ} (a b c d lo hi : ℝ)
    (hr : a < r ∧ r < b) (h : 0 ≤ a) (hb : b < 1)
    (hf : c < MassiveWidth.phase r ∧ MassiveWidth.phase r < d)
    (hc : 0 < c) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hg : -17 < log r ∧ log r < 0)
    (l : lo*d/12 < 1/40-b/24+a^2-b^3+a^4/24-b^5/40-(b^2+b^3)*17/2)
    (u : 1/40-a/24+b^2+b^4/24 < hi*c/12) :
    lo < moment r ∧ moment r < hi := by
  have r0 := h.trans_lt hr.1
  have r1 := hr.2.trans hb
  have f0 := hc.trans hf.1
  have a2 := pow_le_pow_left₀ h hr.1.le 2
  have b2 := pow_le_pow_left₀ r0.le hr.2.le 2
  have b3 := pow_le_pow_left₀ r0.le hr.2.le 3
  have a4 := pow_le_pow_left₀ h hr.1.le 4
  have b4 := pow_le_pow_left₀ r0.le hr.2.le 4
  have b5 := pow_le_pow_left₀ r0.le hr.2.le 5
  have lg := mul_le_mul (add_le_add b2 b3) (show -log r ≤ 17 by linarith [hg.1])
    (by linarith [hg.2]) (by have := r0.trans hr.2; positivity)
  have ng := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r^2+r^3 by positivity) hg.2.le
  rw [moment, normalization r0 r1, weighted r0 r1]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hf.2.le hl,hr.2]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hf.1.le hh,hr.1,
      show 0 ≤ r^3 by positivity,show 0 ≤ r^5 by positivity]

theorem loss_bounds {r ε : ℝ} (hr : 0.0035356 < r ∧ r < 0.0035357)
    (he : 5e-4 < ε ∧ ε < 5.0834e-4)
    (hf : 0.9724 < MassiveWidth.phase r ∧ MassiveWidth.phase r < 0.97263) :
    3.2e-6 < loss r ε ∧ loss r ε < 3.5e-6 := by
  have g := DaughterCorrection.logTauMuon hr
  obtain ⟨r1,r2⟩ := hr
  have r0 : 0 < r := by linarith
  have b2 := pow_le_pow_left₀ r0.le r2.le 2
  have b3 := pow_le_pow_left₀ r0.le r2.le 3
  have lg := mul_le_mul (add_le_add r2.le b2) g.2 (by linarith [g.1]) (by norm_num)
  have ug := mul_le_mul_of_nonneg_left g.1 (show 0 ≤ r+r^2 by positivity)
  have hi : 0.151 < (∫ x in r..1, span r x^2/2) ∧ (∫ x in r..1, span r x^2/2) < 0.153 := by
    rw [interference r0 (by linarith)]
    constructor <;> linarith [show 0 ≤ r^3 by positivity,sq_nonneg r]
  obtain ⟨e1,e2⟩ := he
  obtain ⟨f1,f2⟩ := hf
  have e0 : 0 < ε := by linarith
  have f0 : 0 < MassiveWidth.phase r := by linarith
  have m := mul_lt_mul'' (mul_lt_mul'' r1 e1 (by norm_num) (by norm_num)) hi.1
    (by norm_num) (by norm_num)
  have n := mul_lt_mul'' (mul_lt_mul'' r2 e2 r0.le e0.le) hi.2
    (by positivity) (by linarith [hi.1])
  have z : r*ε^2/4*(MassiveWidth.phase r/12) ≤
      0.0035357*(5.0834e-4:ℝ)^2/4*(0.97263/12) := by gcongr
  rw [loss, normalization r0 (by linarith), square r0 (by linarith)]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith [show 0 ≤ r*ε^2/4*(MassiveWidth.phase r/12) by positivity]

end ParticleTransitions.DaughterMoments
