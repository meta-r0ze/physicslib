import HadronConstants.StrongDressing
import ParticleTransitions.Values
import ParticleTransfer.Values
import Mathlib.Tactic

/-!
# The tau hadronic width on E8

The inclusive hadronic width is split by the final-state quark:

`R_τ = R_ud + R_us`, with the massless parts `R_ud = 3 |V_ud|² h` and
`R_us = 3 |V_us|² h`.  `h` is the strong dressing of one massless quark pair
(`HadronConstants.StrongDressing.h`; `h_bounds` gives `1.207 < h < 1.226`).

The strange channel carries the dimension-two correction of Pich--Prades,
hep-ph/9909244, eqs. (4.1), (4.6) and (4.7):

`δ_us^(2) = -8 (m_s(M_τ)²/M_τ²) Δ^(2)(a_τ)`,

with the normalization `δR_τ = 3 S_EW (δ_ud - δ_us)` of eq. (4.1).  Pich--
Prades eq. (4.6) fixes the minus sign and the factor eight; the coefficients
of `Δ^(2)` through the last computed order are those of
Baikov--Chetyrkin--Kühn, hep-ph/0412350, eq. (12),

`F(a) = 1 + 5.33 a + 46.0 a² + ...`,

where `a = α_s^(3)(M_τ)/π`; the next term is bounded by `model` at twice the
last coefficient, `c₃ ∈ [0, 92]`.  The non-perturbative remainder is the
`model` interval `[-0.010, 0]` (Davier et al., arXiv:1312.1501, quotes about
`-0.006`; that number is used only as a scale, not as an E8 input).

The chain is classified as follows.

* **E8:** `α_s(M_Z)`, the E8 tree `M_Z`, `α`, the colour rows and the tau row
  (through `StrongDressing.h`), `|V_ud|`, `|V_us|` and the dressing `q² =
  515/516`.
* **Supplied for comparison:** the QCD coefficients, α_s(m_τ) from the four-loop RGE flow and the quark-mass running (the
  output of `tools/strong_running_check.py`), the coefficients `1, 5.33, 46.0`
  with their polynomial evaluation checked in Lean.
* **model:** the common colour read scale `μ*`, the fifth QCD coefficient
  `c₅` in `[0, 566]`, the `S_EW` remainder, the strange-mass interval
  `m_s(M_τ) ∈ [0.087, 0.109] GeV`, the next dimension-two coefficient
  `c₃ ∈ [0, 92]`, and `δ_NP ∈ [-0.010, 0]`.

`B_e = Γ(τ → eνν̄)/Γ(τ → all)` is then

`B_e = 1 / (1 + B_μ/B_e + R_τ)`,

and the total lifetime follows from the E8 muon lifetime and the E8
tau/muon electronic-width ratio:

`τ_τ = B_e τ_μ / (Γ(τ → e)/Γ(μ → e))`.

Two CKM readings are kept, neither canonical: the undressed first row
(`vud`, `vus`) and the uniformly dressed first row (`q vud`, `q vus`).
-/

noncomputable section
open HadronConstants
namespace HadronTransitions.TauHadronic

open E8Action.LoopSeries
open ParticleTransfer.Values

/-! ## The strange mass at the tau scale -/

/-- Lower end of the E8 strange-mass scan, `m_s(m_τ)` in GeV.  The value is the
rounded-outward output of `tools/strong_running_check.py`: the strange row at
the common colour scale `μ*`, run down with the same three-loop `γ_m`, `μ*` and
`M_Z` scan as `StrongDressing.asMtau_lo`, `asMtau_hi`. -/
def msMtau_lo : ℝ := 0.087
/-- Upper end of the same scan. -/
def msMtau_hi : ℝ := 0.109
/-- Central value used by the displayed readouts; the interval, not this
midpoint, is the certified input. -/
def msMtau : ℝ := 0.098

/-- Central `(m_s(m_τ)/m_τ)²`, from the tool output at `m_s = 0.098 GeV`
and the E8 tau row. -/
def msOverMtauSq : ℝ := 0.003042

/-- Rounded-outward lower enclosure of `(m_s(m_τ)/m_τ)²`. -/
def msOverMtauSq_lo : ℝ := 0.002397
/-- Rounded-outward upper enclosure. -/
def msOverMtauSq_hi : ℝ := 0.003763

theorem msOverMtauSq_bounds :
    msOverMtauSq_lo < msOverMtauSq ∧ msOverMtauSq < msOverMtauSq_hi := by
  norm_num [msOverMtauSq, msOverMtauSq_lo, msOverMtauSq_hi]

/-! ## The dimension-two strange correction -/

/-- Supplied order 1 strange correction (hep-ph/0412350, eq. 12). -/
def strangeFopt1 : ℝ := 5.33

/-- Supplied order 2 strange correction (hep-ph/0412350, eq. 12). -/
def strangeFopt2 : ℝ := 46.0

/-- Coefficients of the fixed-order dimension-two series through the last
computed order: `1, 5.33, 46.0` (Baikov--Chetyrkin--Kühn, hep-ph/0412350,
eq. (12)). -/
def deltaMsCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => strangeFopt1
  | 2 => strangeFopt2
  | _ => 0

/-- Model bound on the next coefficient, twice the last known one. -/
def deltaMsCubicMax : ℝ := 92

/-- The relative dimension-two correction to `R_us`:
`δ_ms = -8 (m_s/m_τ)² (1 + 5.33 a + 46.0 a² + c₃ a³)`.  The `c₃` term is
explicit and `model`-bounded. -/
def deltaMs (r a c3 : ℝ) : ℝ :=
  -8 * r * (truncate deltaMsCoeff a 2 + c3 * a ^ 3)

theorem deltaMs_truncate_eq (r a c3 : ℝ) :
    deltaMs r a c3 = -8 * r * (1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3) := by
  unfold deltaMs deltaMsCoeff strangeFopt1 strangeFopt2
  rw [truncate]
  norm_num [Finset.sum_range_succ]

/-- Rounded-outward enclosure of `δ_ms` for `r ∈ (0.002397, 0.003763)`,
`a ∈ (0.098, 0.1013)` and `c₃ ∈ [0, 92]`. -/
theorem deltaMs_bounds {r a c3 : ℝ}
    (hr1 : msOverMtauSq_lo < r) (hr2 : r < msOverMtauSq_hi)
    (ha1 : 0.098 < a) (ha2 : a < 0.1013)
    (hc1 : 0 ≤ c3) (hc2 : c3 ≤ deltaMsCubicMax) :
    (-0.064 : ℝ) < deltaMs r a c3 ∧ deltaMs r a c3 < (-0.037 : ℝ) := by
  rw [deltaMs_truncate_eq]
  have hrlo : (0 : ℝ) < msOverMtauSq_lo := by norm_num [msOverMtauSq_lo]
  have hrpos : 0 < r := by linarith
  have hapos : 0 < a := by linarith
  have hcubemax : c3 ≤ 92 := by norm_num [deltaMsCubicMax] at hc2 ⊢; exact hc2
  have h2lo : (0.098 : ℝ) ^ 2 < a ^ 2 := pow_lt_pow_left₀ ha1 (by norm_num) (by norm_num)
  have h2hi : a ^ 2 < (0.1013 : ℝ) ^ 2 := pow_lt_pow_left₀ ha2 hapos.le (by norm_num)
  have h3lo : (0.098 : ℝ) ^ 3 < a ^ 3 := pow_lt_pow_left₀ ha1 (by norm_num) (by norm_num)
  have h3hi : a ^ 3 < (0.1013 : ℝ) ^ 3 := pow_lt_pow_left₀ ha2 hapos.le (by norm_num)
  have hc3a : c3 * a ^ 3 ≤ 92 * (0.1013 : ℝ) ^ 3 :=
    mul_le_mul hcubemax h3hi.le (pow_nonneg hapos.le 3) (by norm_num)
  have hc3anonneg : 0 ≤ c3 * a ^ 3 := mul_nonneg hc1 (pow_nonneg hapos.le 3)
  have hFlo : (1.964 : ℝ) < 1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3 := by
    nlinarith [ha1, h2lo, h3lo, hc3anonneg]
  have hFhi : 1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3 < (2.108 : ℝ) := by
    nlinarith [ha2, h2hi, h3hi, hc3a]
  have hFpos : 0 < 1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3 := by linarith
  constructor
  · have hprod : r * (1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3) <
        msOverMtauSq_hi * 2.108 := by
      nlinarith [hr2, hFhi, hFpos]
    have hnum : -8 * (msOverMtauSq_hi * 2.108) = (-0.063459232 : ℝ) := by
      norm_num [msOverMtauSq_hi]
    nlinarith [hprod]
  · have hprod : msOverMtauSq_lo * 1.964 <
        r * (1 + 5.33 * a + 46.0 * a ^ 2 + c3 * a ^ 3) := by
      nlinarith [hr1, hFlo, hrpos]
    have hnum : -8 * (msOverMtauSq_lo * 1.964) = (-0.037661664 : ℝ) := by
      norm_num [msOverMtauSq_lo]
    nlinarith [hprod]

/-! ## The two CKM readings -/

/-- The dressed `|V_us| = q |V_us|`, with `q² = 515/516`. -/
def vusDressed : ℝ := Real.sqrt ParticleTransfer.Values.q2 * ParticleTransfer.Values.vus

theorem vud_sq_add_vus_sq : vud ^ 2 + vus ^ 2 = ParticleTransfer.CKM.c13 ^ 2 := by
  unfold vud vus
  calc
    (ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.c13) ^ 2 + (ParticleTransfer.CKM.s12 * ParticleTransfer.CKM.c13) ^ 2
        = (ParticleTransfer.CKM.c12 ^ 2 + ParticleTransfer.CKM.s12 ^ 2) * ParticleTransfer.CKM.c13 ^ 2 := by ring
    _ = ParticleTransfer.CKM.c13 ^ 2 := by rw [c12_pyth, one_mul]

theorem vus_sq_bounds : (0.050354 : ℝ) < vus ^ 2 ∧ vus ^ 2 < 0.050356 := by
  have hs := ParticleTransfer.Values.s12_bounds
  have hc := ParticleTransfer.Values.c13_bounds
  have hspos : 0 < ParticleTransfer.CKM.s12 := by linarith [hs.1]
  have hcpos : 0 < ParticleTransfer.CKM.c13 := by linarith [hc.1]
  have hlo : (0.224397 : ℝ) < vus := by
    unfold vus
    have hp := mul_lt_mul'' hs.1 hc.1 (by norm_num) (by norm_num)
    have hc0 : (0.224397 : ℝ) < 0.2243994 * 0.999993 := by norm_num
    linarith
  have hhi : vus < (0.224400 : ℝ) := by
    unfold vus
    calc
      ParticleTransfer.CKM.s12 * ParticleTransfer.CKM.c13 ≤ ParticleTransfer.CKM.s12 * 1 :=
        mul_le_mul_of_nonneg_left hc.2 hspos.le
      _ = ParticleTransfer.CKM.s12 := by rw [mul_one]
      _ < 0.2243995 := hs.2
      _ < 0.224400 := by norm_num
  have hvuspos : (0 : ℝ) ≤ vus := by linarith [hlo]
  constructor
  · have hp := pow_lt_pow_left₀ hlo (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
    have hc0 : (0.050354 : ℝ) < 0.224397 ^ 2 := by norm_num
    linarith
  · have hp := pow_lt_pow_left₀ hhi hvuspos (by norm_num : (2 : ℕ) ≠ 0)
    have hc0 : (0.224400 : ℝ) ^ 2 < 0.050356 := by norm_num
    linarith

theorem vSumSq_bounds : (0.999986 : ℝ) < vud ^ 2 + vus ^ 2 ∧ vud ^ 2 + vus ^ 2 ≤ 1 := by
  rw [vud_sq_add_vus_sq]
  have hc := ParticleTransfer.Values.c13_bounds
  have hcpos : 0 < ParticleTransfer.CKM.c13 := by linarith [hc.1]
  constructor
  · have hp := pow_lt_pow_left₀ hc.1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
    have hc0 : (0.999986 : ℝ) < 0.999993 ^ 2 := by norm_num
    linarith
  · nlinarith [hc.1, hc.2]

theorem vusDressed_sq_bounds :
    (0.050256 : ℝ) < vusDressed ^ 2 ∧ vusDressed ^ 2 < 0.050259 := by
  have hv := vus_sq_bounds
  have hq : ParticleTransfer.CKMDressing.q2 = (515 : ℝ) / 516 := by
    norm_num [ParticleTransfer.CKMDressing.q2]
  unfold vusDressed
  rw [mul_pow, Real.sq_sqrt (le_of_lt ParticleTransfer.CabibboDressing.q2_pos), hq]
  constructor <;> nlinarith [hv.1, hv.2]

theorem vSumSqDressed_bounds :
    (0.99803 : ℝ) < vudDressed ^ 2 + vusDressed ^ 2 ∧
      vudDressed ^ 2 + vusDressed ^ 2 < (0.99810 : ℝ) := by
  have hvud := ParticleTransfer.Values.vudDressed_bounds
  have hvus := vusDressed_sq_bounds
  have hvudpos : 0 < vudDressed := by linarith [hvud.1]
  have hv1 : (0.97354 : ℝ) ^ 2 < vudDressed ^ 2 :=
    pow_lt_pow_left₀ hvud.1 (by norm_num) (by norm_num)
  have hv2 : vudDressed ^ 2 < (0.97357 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hvud.2 hvudpos.le (by norm_num)
  constructor <;> nlinarith [hv1, hv2, hvus.1, hvus.2]

/-! ## The hadronic width -/

/-- `R_τ = R_ud + R_us (1 + δ_ms) + δ_NP`, written as the massless pair
plus the strange-channel correction. -/
def Rtau (VudSq VusSq h δms δNP : ℝ) : ℝ :=
  3 * h * (VudSq + VusSq) + 3 * h * VusSq * δms + δNP

theorem Rtau_eq_split (VudSq VusSq h δms δNP : ℝ) :
    Rtau VudSq VusSq h δms δNP =
      3 * h * VudSq + 3 * h * VusSq * (1 + δms) + δNP := by
  unfold Rtau
  ring

/-- The common strong-dressing point: `α_s` midpoint, `S_EW` midpoint, `c₅ = 0`. -/
def alphaStrongMid : ℝ := 0.313
/-- Expansion variable at the supplied running midpoint (tools/strong_running_check.py). -/
def aMtau : ℝ := alphaStrongMid / Real.pi
/-- Supplied electroweak midpoint from the StrongDressing window. -/
def sEWMtau : ℝ := 1.0197
def c5Mtau : ℝ := 0
def hMtau : ℝ := HadronConstants.StrongDressing.h aMtau sEWMtau c5Mtau

theorem hMtau_bounds : (1.207 : ℝ) < hMtau ∧ hMtau < 1.226 := by
  have hp : 0 < Real.pi := Real.pi_pos
  apply HadronConstants.StrongDressing.h_bounds
  · unfold aMtau alphaStrongMid
    rw [div_lt_div_iff_of_pos_right hp]
    norm_num [HadronConstants.StrongDressing.asMtau_lo]
  · unfold aMtau alphaStrongMid
    rw [div_lt_div_iff_of_pos_right hp]
    norm_num [HadronConstants.StrongDressing.asMtau_hi]
  · norm_num [sEWMtau, HadronConstants.StrongDressing.sEW_lo]
  · norm_num [sEWMtau, HadronConstants.StrongDressing.sEW_hi]
  · norm_num [c5Mtau]
  · norm_num [c5Mtau, HadronConstants.StrongDressing.c5Max, HadronConstants.StrongDressing.c5Estimate]

/-- The model midpoint of the non-perturbative interval; the interval is the
input, the midpoint only places the displayed value. -/
def deltaNPMid : ℝ := -0.005

theorem aMtau_bounds : (0.098 : ℝ) < aMtau ∧ aMtau < 0.1013 := by
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · unfold aMtau alphaStrongMid
    rw [lt_div_iff₀ hp]
    nlinarith [Real.pi_lt_d20]
  · unfold aMtau alphaStrongMid
    rw [div_lt_iff₀ hp]
    nlinarith [Real.pi_gt_d20]

theorem deltaMsMtau_bounds :
    (-0.064 : ℝ) < deltaMs msOverMtauSq aMtau 0 ∧
      deltaMs msOverMtauSq aMtau 0 < (-0.037 : ℝ) := by
  exact deltaMs_bounds msOverMtauSq_bounds.1 msOverMtauSq_bounds.2
    aMtau_bounds.1 aMtau_bounds.2 (by norm_num) (by norm_num [deltaMsCubicMax])

theorem Rtau_undressed_bounds :
    (3.599 : ℝ) < Rtau (vud ^ 2) (vus ^ 2) hMtau
      (deltaMs msOverMtauSq aMtau 0) deltaNPMid ∧
    Rtau (vud ^ 2) (vus ^ 2) hMtau
      (deltaMs msOverMtauSq aMtau 0) deltaNPMid < (3.671 : ℝ) := by
  obtain ⟨hh1, hh2⟩ := hMtau_bounds
  obtain ⟨hd1, hd2⟩ := deltaMsMtau_bounds
  obtain ⟨hv1, hv2⟩ := vSumSq_bounds
  obtain ⟨hs1, hs2⟩ := vus_sq_bounds
  have hSprod : (1.207 : ℝ) * 0.999986 < hMtau * (vud ^ 2 + vus ^ 2) :=
    mul_lt_mul'' hh1 hv1 (by norm_num) (by norm_num)
  have hSprod_hi : hMtau * (vud ^ 2 + vus ^ 2) < (1.226 : ℝ) := by
    have hle : hMtau * (vud ^ 2 + vus ^ 2) ≤ hMtau * 1 :=
      mul_le_mul_of_nonneg_left hv2 (by linarith [hh1])
    nlinarith [hle, hh2]
  have hVlo : hMtau * vus ^ 2 < (1.226 : ℝ) * 0.050356 :=
    mul_lt_mul'' hh2 hs2 (by linarith [hh1]) (by linarith [hs1])
  have hVhi : (1.207 : ℝ) * 0.050354 < hMtau * vus ^ 2 :=
    mul_lt_mul'' hh1 hs1 (by norm_num) (by norm_num)
  have hneglo : 3 * (hMtau * vus ^ 2) * deltaMs msOverMtauSq aMtau 0 >
      3 * ((1.226 : ℝ) * 0.050356) * (-0.064) := by
    nlinarith [hVlo, hd1]
  have hnephi : 3 * (hMtau * vus ^ 2) * deltaMs msOverMtauSq aMtau 0 <
      3 * ((1.207 : ℝ) * 0.050354) * (-0.037) := by
    nlinarith [hVhi, hd2]
  unfold Rtau deltaNPMid
  constructor <;> nlinarith [hSprod, hSprod_hi, hneglo, hnephi]

theorem Rtau_dressed_bounds :
    (3.592 : ℝ) < Rtau (vudDressed ^ 2) (vusDressed ^ 2) hMtau
      (deltaMs msOverMtauSq aMtau 0) deltaNPMid ∧
    Rtau (vudDressed ^ 2) (vusDressed ^ 2) hMtau
      (deltaMs msOverMtauSq aMtau 0) deltaNPMid < (3.6642 : ℝ) := by
  obtain ⟨hh1, hh2⟩ := hMtau_bounds
  obtain ⟨hd1, hd2⟩ := deltaMsMtau_bounds
  obtain ⟨hv1, hv2⟩ := vSumSqDressed_bounds
  obtain ⟨hs1, hs2⟩ := vusDressed_sq_bounds
  have hSprod : (1.207 : ℝ) * 0.99803 < hMtau * (vudDressed ^ 2 + vusDressed ^ 2) :=
    mul_lt_mul'' hh1 hv1 (by norm_num) (by norm_num)
  have hSprod_hi : hMtau * (vudDressed ^ 2 + vusDressed ^ 2) < (1.226 : ℝ) := by
    have hle : hMtau * (vudDressed ^ 2 + vusDressed ^ 2) ≤ hMtau * 0.99810 :=
      mul_le_mul_of_nonneg_left hv2.le (by linarith [hh1])
    nlinarith [hle, hh2]
  have hVlo : hMtau * vusDressed ^ 2 < (1.226 : ℝ) * 0.050259 :=
    mul_lt_mul'' hh2 hs2 (by linarith [hh1]) (by linarith [hs1])
  have hVhi : (1.207 : ℝ) * 0.050256 < hMtau * vusDressed ^ 2 :=
    mul_lt_mul'' hh1 hs1 (by norm_num) (by norm_num)
  have hneglo : 3 * (hMtau * vusDressed ^ 2) * deltaMs msOverMtauSq aMtau 0 >
      3 * ((1.226 : ℝ) * 0.050259) * (-0.064) := by
    nlinarith [hVlo, hd1]
  have hnephi : 3 * (hMtau * vusDressed ^ 2) * deltaMs msOverMtauSq aMtau 0 <
      3 * ((1.207 : ℝ) * 0.050256) * (-0.037) := by
    nlinarith [hVhi, hd2]
  unfold Rtau deltaNPMid
  constructor <;> nlinarith [hSprod, hSprod_hi, hneglo, hnephi]

/-- The undressed first-row reading of `R_τ`. -/
def RtauUndressed : ℝ :=
  Rtau (vud ^ 2) (vus ^ 2) hMtau
    (deltaMs msOverMtauSq aMtau 0) deltaNPMid

/-- The uniformly dressed first-row reading of `R_τ`. -/
def RtauDressed : ℝ :=
  Rtau (vudDressed ^ 2) (vusDressed ^ 2) hMtau
    (deltaMs msOverMtauSq aMtau 0) deltaNPMid

theorem RtauUndressed_bounds :
    (3.599 : ℝ) < RtauUndressed ∧ RtauUndressed < (3.671 : ℝ) :=
  Rtau_undressed_bounds

theorem RtauDressed_bounds :
    (3.592 : ℝ) < RtauDressed ∧ RtauDressed < (3.6642 : ℝ) :=
  Rtau_dressed_bounds

/-! ## `B_e` and the total tau lifetime -/

/-- `B_e = 1/(1 + B_μ/B_e + R_τ)`. -/
def Be (RtauValue : ℝ) : ℝ :=
  1 / (1 + ParticleTransitions.Values.muOverECorrected + RtauValue)

/-- Electronic branching fraction, undressed first row. -/
def BeUndressed : ℝ := Be RtauUndressed
/-- Electronic branching fraction, dressed first row. -/
def BeDressed : ℝ := Be RtauDressed

theorem be_undressed_bounds :
    (0.1771 : ℝ) < BeUndressed ∧ BeUndressed < (0.1796 : ℝ) := by
  have hr := RtauUndressed_bounds
  have hm := ParticleTransitions.Values.muOverECorrected_bounds
  have hden : (0 : ℝ) < 1 + ParticleTransitions.Values.muOverECorrected + RtauUndressed := by
    linarith
  unfold BeUndressed Be
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [hr.2, hm.2]
  · rw [div_lt_iff₀ hden]
    nlinarith [hr.1, hm.1]

theorem be_dressed_bounds :
    (0.1771 : ℝ) < BeDressed ∧ BeDressed < (0.1798 : ℝ) := by
  have hr := RtauDressed_bounds
  have hm := ParticleTransitions.Values.muOverECorrected_bounds
  have hden : (0 : ℝ) < 1 + ParticleTransitions.Values.muOverECorrected + RtauDressed := by
    linarith
  unfold BeDressed Be
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [hr.2, hm.2]
  · rw [div_lt_iff₀ hden]
    nlinarith [hr.1, hm.1]

/-- `τ_τ = B_e τ_μ / (Γ(τ → e)/Γ(μ → e))`. -/
def tauLifetimeSeconds (BeValue : ℝ) : ℝ :=
  BeValue * ParticleTransitions.Values.muonLifetimeSeconds /
    ParticleTransitions.Values.universality

def tauLifetimeUndressedSeconds : ℝ := tauLifetimeSeconds BeUndressed
def tauLifetimeDressedSeconds : ℝ := tauLifetimeSeconds BeDressed

theorem tauLifetime_bounds :
    ((2.890e-13 : ℝ) < tauLifetimeUndressedSeconds ∧
      tauLifetimeUndressedSeconds < (2.932e-13 : ℝ)) ∧
    ((2.890e-13 : ℝ) < tauLifetimeDressedSeconds ∧
      tauLifetimeDressedSeconds < (2.936e-13 : ℝ)) := by
  have hbu := be_undressed_bounds
  have hbd := be_dressed_bounds
  have hmu := ParticleTransitions.Values.muonLifetimeSeconds_bounds
  have hu := ParticleTransitions.Values.universality_bounds
  have hupos : (0 : ℝ) < ParticleTransitions.Values.universality := by linarith [hu.1]
  have hmupos : (0 : ℝ) < ParticleTransitions.Values.muonLifetimeSeconds := by linarith [hmu.1]
  have hBu_pos : (0 : ℝ) < BeUndressed := by linarith [hbu.1]
  have hBd_pos : (0 : ℝ) < BeDressed := by linarith [hbd.1]
  constructor
  · constructor
    · have hprod : (0.1771 : ℝ) * 2.1969728e-6 <
          BeUndressed * ParticleTransitions.Values.muonLifetimeSeconds :=
        mul_lt_mul'' hbu.1 hmu.1 (by norm_num) (by norm_num)
      have hconst : (2.890e-13 : ℝ) * 1.3461e6 < 0.1771 * 2.1969728e-6 := by norm_num
      have hU : (2.890e-13 : ℝ) * ParticleTransitions.Values.universality <
          (2.890e-13 : ℝ) * 1.3461e6 :=
        mul_lt_mul_of_pos_left hu.2 (by norm_num)
      unfold tauLifetimeUndressedSeconds tauLifetimeSeconds
      rw [lt_div_iff₀ hupos]
      linarith
    · have hprod : BeUndressed * ParticleTransitions.Values.muonLifetimeSeconds <
          (0.1796 : ℝ) * 2.1969821e-6 :=
        mul_lt_mul'' hbu.2 hmu.2 hBu_pos.le hmupos.le
      have hconst : (0.1796 : ℝ) * 2.1969821e-6 < (2.932e-13 : ℝ) * 1.3458e6 := by norm_num
      have hU : (2.932e-13 : ℝ) * 1.3458e6 <
          (2.932e-13 : ℝ) * ParticleTransitions.Values.universality :=
        mul_lt_mul_of_pos_left hu.1 (by norm_num)
      unfold tauLifetimeUndressedSeconds tauLifetimeSeconds
      rw [div_lt_iff₀ hupos]
      linarith
  · constructor
    · have hprod : (0.1771 : ℝ) * 2.1969728e-6 <
          BeDressed * ParticleTransitions.Values.muonLifetimeSeconds :=
        mul_lt_mul'' hbd.1 hmu.1 (by norm_num) (by norm_num)
      have hconst : (2.890e-13 : ℝ) * 1.3461e6 < 0.1771 * 2.1969728e-6 := by norm_num
      have hU : (2.890e-13 : ℝ) * ParticleTransitions.Values.universality <
          (2.890e-13 : ℝ) * 1.3461e6 :=
        mul_lt_mul_of_pos_left hu.2 (by norm_num)
      unfold tauLifetimeDressedSeconds tauLifetimeSeconds
      rw [lt_div_iff₀ hupos]
      linarith
    · have hprod : BeDressed * ParticleTransitions.Values.muonLifetimeSeconds <
          (0.1798 : ℝ) * 2.1969821e-6 :=
        mul_lt_mul'' hbd.2 hmu.2 hBd_pos.le hmupos.le
      have hconst : (0.1798 : ℝ) * 2.1969821e-6 < (2.936e-13 : ℝ) * 1.3458e6 := by norm_num
      have hU : (2.936e-13 : ℝ) * 1.3458e6 <
          (2.936e-13 : ℝ) * ParticleTransitions.Values.universality :=
        mul_lt_mul_of_pos_left hu.1 (by norm_num)
      unfold tauLifetimeDressedSeconds tauLifetimeSeconds
      rw [div_lt_iff₀ hupos]
      linarith

end HadronTransitions.TauHadronic
