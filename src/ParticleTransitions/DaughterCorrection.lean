import ParticleTransitions.RadiativeIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
namespace ParticleTransitions.DaughterCorrection
open RadiativeIntegrals Real

/-- Published mathematics. Nir, SLAC-PUB-4847 (1989), (12), with his h(0)−h(r)
in the additive width convention of van Ritbergen–Stuart, hep-ph/9904240,
(2.8). Their half-shift includes 16π² r^(3/2). We use the closed form
without claiming a derivation from the inclusive integrand. -/
def shift (r : ℝ) : ℝ :=
  let s := √r
  let L := log r
  let F := -(1-r^2)*(25/4-239*r/3+25*r^2/4)
    + r*L*(20+90*r-4*r^2/3+17*r^3/3)
    + r^2*L^2*(36+r^2)
    + (1-r^2)*(17/3-64*r/3+17*r^2/3)*log (1-r)
    - 4*(1+30*r^2+r^4)*L*log (1-r)
    - (1+16*r^2+r^4)*(6*dilog r-π^2)
    - 32*r*s*(1+r)*(π^2-4*dilog s+4*dilog (-s)-2*L*log ((1-s)/(1+s)))
  show ℝ from -F - (25/4-π^2)

/-- Bound the series after its linear term on either side of zero. -/
private theorem tail {x u : ℝ} (hx : |x| ≤ u) (hu : u < 1) :
    |dilog x - x| ≤ u^2/(1-u) := by
  have u0 := (abs_nonneg x).trans hx
  let f := fun n : ℕ => x^(n+1)/(n+1 : ℝ)^2
  have h (n : ℕ) : ‖f (n+1)‖ ≤ u^2 * u^n := by
    simp only [f, Real.norm_eq_abs, abs_div, abs_pow]
    refine le_trans (div_le_self (by positivity) ?_) ?_
    · rw [abs_of_nonneg (by positivity)]
      exact one_le_pow₀ (by push_cast; linarith)
    · rw [← pow_add, show n+1+1 = 2+n by omega]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have g := (hasSum_geometric_of_lt_one u0 hu).mul_left (u^2)
  have hs := Summable.of_norm_bounded g.summable h
  have hf : Summable f := (summable_nat_add_iff 1).mp hs
  change |(∑' n, f n) - x| ≤ _
  rw [hf.tsum_eq_zero_add, show f 0 = x by simp [f], add_sub_cancel_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum h g.summable).trans_eq (by rw [g.tsum_eq, div_eq_mul_inv]))

private def plus (r l s b p d : ℝ) :=
  4*b*l*(1+30*r^2+r^4)+b*(17+64*r^3)/3+6*d*(1+16*r^2+r^4)+
    l*r*(20+90*r+17*r^3/3)+32*p^2*r*s*(1+r)+239*r^3/3

private def minus (r l s b p h t : ℝ) :=
  b*(17*r^4+64*r)/3+128*h*r*s*(1+r)+l^2*r^2*(36+r^2)+4*l*r^3/3+
    64*l*r*s*t*(1+r)+p^2*r^2*(16+r^2)+25*r^4/4+239*r/3

private theorem plus_le {r l s b p d R L S B P D : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hs : 0 ≤ s) (hb : 0 ≤ b) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (ar : r ≤ R) (al : l ≤ L) (as' : s ≤ S) (ab : b ≤ B) (ap : p ≤ P) (ad : d ≤ D) :
    plus r l s b p d ≤ plus R L S B P D := by
  unfold plus
  have := hd.trans ad
  have := hr.trans ar
  have := hl.trans al
  have := hs.trans as'
  have := hb.trans ab
  have := hp.trans ap
  gcongr

private theorem minus_le {r l s b p h t R L S B P H T : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hs : 0 ≤ s) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hh : 0 ≤ h) (ht : 0 ≤ t)
    (ar : r ≤ R) (al : l ≤ L) (as' : s ≤ S) (ab : b ≤ B) (ap : p ≤ P)
    (ah : h ≤ H) (at' : t ≤ T) :
    minus r l s b p h t ≤ minus R L S B P H T := by
  have := hh.trans ah
  unfold minus
  have := ht.trans at'
  have := hr.trans ar
  have := hl.trans al
  have := hs.trans as'
  have := hb.trans ab
  have := hp.trans ap
  gcongr

private theorem log_pair {z : ℝ} (hz : 0 < z) :
    1 - 1/z ≤ log z ∧ log z ≤ z-1 := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv, ← one_div] at h
  exact ⟨by linarith, log_le_sub_one_of_pos hz⟩

set_option maxHeartbeats 1200000 in
private theorem enclose {r : ℝ} (a b c d x y low high : ℝ)
    (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c) (hx : 0 < x) (hy : y < 1) (y0 : 0 ≤ y)
    (hr : a < r ∧ r < b) (hl : c ≤ -log r ∧ -log r ≤ d)
    (hs : x^2 ≤ a ∧ b ≤ y^2)
    (hd : 0 ≤ a-b^2/(1-b)) (hh : 0 ≤ 2*x-2*y^2/(1-y))
    (lo : low < plus a c x a 3.14159 (a-b^2/(1-b)) -
       minus b d y (b/(1-b)) 3.14160 (2*y/(1-y)) (2*y/(1-y)))
    (hi : plus b d y (b/(1-b)) 3.14160 (b/(1-b)) -
       minus a c x a 3.14159 (2*x-2*y^2/(1-y)) (2*x/(1+x)) < high) :
    low < shift r ∧ shift r < high := by
  have hb0 := (sub_pos.mpr hb).ne'
  have hy0 := (sub_pos.mpr hy).ne'
  have r0 := ha.trans hr.1
  have r1 := hr.2.trans hb
  have s0 : x ≤ √r := (Real.le_sqrt hx.le r0.le).mpr (hs.1.trans hr.1.le)
  have s1 : √r ≤ y := (Real.sqrt_le_iff.mpr ⟨by linarith, hr.2.le.trans hs.2⟩)
  have s2 := s1.trans_lt hy
  have dt := abs_le.mp (tail (by rw [abs_of_pos r0]; exact hr.2.le : |r| ≤ b) hb)
  have dl : a-b^2/(1-b) ≤ dilog r := by linarith [dt.1, hr.1]
  have du : dilog r ≤ b/(1-b) := by
    rw [show b/(1-b) = b+b^2/(1-b) by field_simp [hb0,hy0] <;> ring]
    linarith [dt.2, hr.2]
  have sp := abs_le.mp (tail (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact s1 : |√r| ≤ y) hy)
  have sn := abs_le.mp (tail (by rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)]; exact s1 : |-√r| ≤ y) hy)
  have h1 : 2*x-2*y^2/(1-y) ≤ dilog (√r) - dilog (-√r) := by
    rw [mul_div_assoc]; linarith [sp.1,sn.2]
  have h2 : dilog (√r) - dilog (-√r) ≤ 2*y/(1-y) := by
    rw [show 2*y/(1-y) = 2*y + 2*(y^2/(1-y)) by field_simp [hb0,hy0] <;> ring]
    linarith [sp.2,sn.1]
  obtain ⟨b1,b2⟩ := log_pair (sub_pos.mpr r1)
  have bl : a ≤ -log (1-r) := by linarith [hr.1]
  have bu : -log (1-r) ≤ b/(1-b) := by
    have h := one_div_le_one_div_of_le (sub_pos.mpr hb) (sub_le_sub_left hr.2.le 1)
    rw [show b/(1-b) = 1/(1-b)-1 by field_simp [hb0,hy0] <;> ring]
    linarith
  have v := sqrt_nonneg r
  obtain ⟨t1,t2⟩ := log_pair (div_pos (sub_pos.mpr s2) (show 0 < 1+√r by positivity))
  rw [one_div, inv_div] at t1
  have tl : 2*x/(1+x) ≤ -log ((1-√r)/(1+√r)) := by
    have z : (1-√r)/(1+√r) ≤ (1-x)/(1+x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [show 2*x/(1+x) = 1-(1-x)/(1+x) by field_simp [hb0,hy0] <;> ring]
    linarith
  have tu : -log ((1-√r)/(1+√r)) ≤ 2*y/(1-y) := by
    have z : (1+√r)/(1-√r) ≤ (1+y)/(1-y) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    rw [show 2*y/(1-y) = (1+y)/(1-y)-1 by field_simp [hb0,hy0] <;> ring]
    linarith
  have pl : (3.14159 : ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  have pu : π ≤ 3.14160 := by linarith [Real.pi_lt_d20]
  have eq : shift r = plus r (-log r) (√r) (-log (1-r)) π (dilog r) -
      minus r (-log r) (√r) (-log (1-r)) π (dilog (√r)-dilog (-√r))
        (-log ((1-√r)/(1+√r))) := by unfold shift plus minus; ring
  rw [eq]
  constructor
  · exact lo.trans_le (sub_le_sub
      (plus_le ha.le hc hx.le ha.le (by norm_num) hd hr.1.le hl.1 s0 bl pl dl)
      (minus_le r0.le (hc.trans hl.1) v (ha.le.trans bl) pi_pos.le (hh.trans h1)
        (le_trans (by positivity) tl) hr.2.le hl.2 s1 bu pu h2 tu))
  · exact lt_of_le_of_lt (sub_le_sub
      (plus_le r0.le (hc.trans hl.1) v (ha.le.trans bl) pi_pos.le (hd.trans dl)
        hr.2.le hl.2 s1 bu pu du)
      (minus_le ha.le hc hx.le ha.le (by norm_num) hh (by positivity)
        hr.1.le hl.1 s0 bl pl h1 tl)) hi

set_option maxHeartbeats 1000000 in
theorem muon {r : ℝ} (hr : 2.339010665e-5 < r ∧ r < 2.339010668e-5)
    (hl : 10.662 ≤ -log r ∧ -log r ≤ 10.664) :
    0.0044277 < shift r ∧ shift r < 0.004429 := by
  apply enclose _ _ _ _ 0.004836 0.004837 _ _ _ _ _ _ _ _ hr hl <;>
    norm_num [plus,minus]

theorem tauElectron {r : ℝ} (hr : 8.2698e-8 < r ∧ r < 8.2700e-8)
    (hl : -17 < log r ∧ log r < -16) :
    2.61e-5 < shift r ∧ shift r < 2.82e-5 := by
  apply enclose _ _ 16 17 0.000287 0.000288 _ _ _ _ _ _ _ _ hr
    ⟨by linarith,by linarith⟩ <;> norm_num [plus,minus]

theorem logTauMuon {r : ℝ} (hr : 0.0035356 < r ∧ r < 0.0035357) :
    5.639 ≤ -log r ∧ -log r ≤ 5.652 := by
  have h0 : 0 < r := by linarith [hr.1]
  have h := log_pair (show 0 < (2:ℝ)^8*r by positivity)
  rw [log_mul (by norm_num) h0.ne',log_pow] at h
  push_cast at h
  have hi : 1 / ((2:ℝ)^8*r) < 1.105 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [hr.1]
  constructor <;> linarith [hr.2,h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem tauMuon {r : ℝ} (hr : 0.0035356 < r ∧ r < 0.0035357) :
    0.281 < shift r ∧ shift r < 0.285 := by
  apply enclose _ _ _ _ 0.05946 0.05947 _ _ _ _ _ _ _ _ hr (logTauMuon hr) <;>
    norm_num [plus,minus]

end ParticleTransitions.DaughterCorrection
