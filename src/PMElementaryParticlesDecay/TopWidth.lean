import PMAction.VATrace
import PMConstants.ElectroweakBounds
import PMFermionConstants.LinkBudget
import PMFermionConstants.TopReading
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The top's width: `t → q W`

Two-body decay of the top record into a down-type daughter and an on-shell W, through the
charged-current vertex `(g/(2√2)) γ^μ (1 − γ⁵)` (PMAction `ChargedCurrent`, `VATrace.L = 1 − γ⁵`).

* `polSum`: the W polarization sum `−g_{μν} + k_μ k_ν / M²`. At rest (`polSum_rest`) it is the
  projector onto the three spatial directions, the polarizations of a massive link mode
  (EP `GaugeModes.massive_polarizations`).
* `polarization_contraction`: the V−A trace (`VATrace.W`) contracted with `polSum`:
  `16 a·b + 8 (2 (a·k)(b·k) − k² a·b)/M²`.
* Kinematics in the top's rest frame (`pt`, `pb`, `kW`): the daughter along `+z`, the W recoiling
  (`momentum_conservation`, `kW_mass`: `k² = M²`). `top_contraction`: the contraction is
  `4 (m² − M²)(m² + 2M²)/M²`; `averaged_amplitude`: with `g²/8` and the average over the top's
  two spin states, `g² (m² − M²)(m² + 2M²)/(4M²)`.
* `width`, `width_two_body`: momentum `(m² − M²)/(2m)` times the averaged amplitude over `8π m²`,
  with `g²/(8M²) = G/√2` (Decay `WeakMatching.matching_from_reference`), is
  `G m³/(8π√2) (1 − x)² (1 + 2x)`, `x = M²/m²`.
* `topWidth`: the E8 values in electron units: `G = fermi`, `m = linkBudget` (the t row),
  `M² = wMassSquared` (tree). `top_width_value`: `topWidth = vevRatio/(32π√2) (1 − g²/2)² (1 + g²)`
  (`x = g²/2`), about `3000` electron masses (`1.5 GeV`).
* `top_width_bound`: `TopReading.TopWidthBound topWidth`, so colour never reads the top
  (`TopReading.top_unread`).

Premises. The daughter is massless here (`pb`). The b row is a colour row compared only
as a ratio, so it has no absolute mass to insert; a massive daughter lowers the width, and the
bound has a margin of about `100`. Daughter sum: summing over the three down-type daughters gives
`Σ_q |V_tq|² = 1` (unitarity of the mixing), so the total equals the single formula.
-/

noncomputable section
namespace PMElementaryParticlesDecay.TopWidth
open PMAction.VATrace

/-! ## The polarization sum and the trace -/

/-- `−g_{μν} + k_μ k_ν Mi`, with `Mi = 1/M²`. -/
def polSum (k : Fin 4 → ℂ) (Mi : ℂ) (μ ν : Fin 4) : ℂ :=
  -(if μ = ν then η μ else 0) + η μ * η ν * k μ * k ν * Mi

/-- **At rest the sum is the projector onto the three spatial polarizations.** -/
theorem polSum_rest (M Mi : ℂ) (hMi : M * M * Mi = 1) (μ ν : Fin 4) :
    polSum ![M, 0, 0, 0] Mi μ ν = if μ = ν ∧ μ ≠ 0 then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [polSum, η, hMi]

set_option maxHeartbeats 4000000 in
/-- **The V−A trace contracted with the polarization sum.** -/
theorem polarization_contraction (a b k : Fin 4 → ℂ) (Mi : ℂ) :
    ∑ μ, ∑ ν, W a b μ ν * polSum k Mi μ ν =
      16 * mdot a b + 8 * (2 * mdot a k * mdot b k - mdot k k * mdot a b) * Mi := by
  simp only [double_projector, tr4_closed]
  simp [Fin.sum_univ_four, T, polSum, η, mdot]
  ring

/-! ## Rest-frame kinematics -/

/-- The top at rest. -/
def pt (m : ℂ) : Fin 4 → ℂ := ![m, 0, 0, 0]
/-- The massless daughter along `+z`, energy `(m² − M²)/(2m)`. -/
def pb (m M : ℂ) : Fin 4 → ℂ := ![(m ^ 2 - M ^ 2) / (2 * m), 0, 0, (m ^ 2 - M ^ 2) / (2 * m)]
/-- The recoiling W. -/
def kW (m M : ℂ) : Fin 4 → ℂ :=
  ![m - (m ^ 2 - M ^ 2) / (2 * m), 0, 0, -((m ^ 2 - M ^ 2) / (2 * m))]

theorem momentum_conservation (m M : ℂ) : pt m = pb m M + kW m M := by
  funext i
  fin_cases i <;> simp [pt, pb, kW]

theorem kW_mass (m M : ℂ) (hm : m ≠ 0) : mdot (kW m M) (kW m M) = M ^ 2 := by
  simp [mdot, kW]
  field_simp
  ring

theorem top_contraction (m M : ℂ) (hm : m ≠ 0) (hM : M ≠ 0) :
    ∑ μ, ∑ ν, W (pb m M) (pt m) μ ν * polSum (kW m M) (1 / M ^ 2) μ ν =
      4 * (m ^ 2 - M ^ 2) * (m ^ 2 + 2 * M ^ 2) / M ^ 2 := by
  rw [polarization_contraction]
  simp [mdot, pb, pt, kW]
  field_simp
  ring

/-- **The spin-averaged squared amplitude**: vertex `g²/8`, average over the top's two spins. -/
theorem averaged_amplitude (g2 m M : ℂ) (hm : m ≠ 0) (hM : M ≠ 0) :
    g2 / 8 * (∑ μ, ∑ ν, W (pb m M) (pt m) μ ν * polSum (kW m M) (1 / M ^ 2) μ ν) / 2 =
      g2 * (m ^ 2 - M ^ 2) * (m ^ 2 + 2 * M ^ 2) / (4 * M ^ 2) := by
  rw [top_contraction m M hm hM]
  field_simp
  ring

/-! ## The width -/

/-- `G m³/(8π√2) (1 − x)² (1 + 2x)`, `x = M²/m²`. -/
def width (G m M2 : ℝ) : ℝ :=
  G * m ^ 3 / (8 * Real.pi * Real.sqrt 2) * (1 - M2 / m ^ 2) ^ 2 * (1 + 2 * M2 / m ^ 2)

/-- **Two-body width**: momentum times the averaged amplitude (with `g² = 8 M² G/√2`) over
`8π m²`. -/
theorem width_two_body (G m M2 : ℝ) (hm : 0 < m) (hM : 0 < M2) :
    width G m M2 = (m ^ 2 - M2) / (2 * m) *
      ((8 * M2 * G / Real.sqrt 2) * (m ^ 2 - M2) * (m ^ 2 + 2 * M2) / (4 * M2)) /
        (8 * Real.pi * m ^ 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hm' : m ≠ 0 := hm.ne'
  have hM' : M2 ≠ 0 := hM.ne'
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold width
  field_simp
  ring

/-! ## The E8 top -/

open PMConstants PMConstants.ElectroweakE8 PMSubstrate

abbrev topMass : ℝ := PMFermionConstants.LinkBudget.linkBudget
abbrev wMass2 : ℝ := GaugeSpectrum.wMassSquared causalCoupling 1
abbrev fermiE : ℝ := fermi causalCoupling 1

/-- The top's width in electron units. -/
def topWidth : ℝ := width fermiE topMass wMass2

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma vevRatio_ne : vevRatio causalCoupling ≠ 0 := by
  have := JointConstants.vev_ratio_bounds
  exact ne_of_gt (by linarith [this.1])

lemma topMass_sq : topMass ^ 2 = vevRatio causalCoupling ^ 2 / 2 := by
  show (vevRatio causalCoupling / Real.sqrt 2) ^ 2 = _
  rw [div_pow, sqrt2_sq]

lemma ratio_eq : wMass2 / topMass ^ 2 = weakSquared causalCoupling / 2 := by
  have hv := vevRatio_ne
  rw [topMass_sq]
  show weakSquared causalCoupling * (vev causalCoupling 1) ^ 2 / 4 /
    (vevRatio causalCoupling ^ 2 / 2) = _
  unfold vev
  field_simp
  ring

lemma fermi_top_cube : fermiE * topMass ^ 3 = vevRatio causalCoupling / 4 := by
  have hv := vevRatio_ne
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have h : fermiE * topMass ^ 3 = vevRatio causalCoupling / (2 * Real.sqrt 2 ^ 2) := by
    rw [pow_succ, topMass_sq]
    show 1 / (Real.sqrt 2 * (vev causalCoupling 1) ^ 2) *
      (vevRatio causalCoupling ^ 2 / 2 * (vevRatio causalCoupling / Real.sqrt 2)) = _
    unfold vev
    field_simp
  rw [h, sqrt2_sq]
  ring

/-- **The E8 top width**, `x = g²/2`. -/
theorem top_width_value :
    topWidth = vevRatio causalCoupling / (32 * Real.pi * Real.sqrt 2) *
      (1 - weakSquared causalCoupling / 2) ^ 2 * (1 + weakSquared causalCoupling) := by
  unfold topWidth width
  rw [fermi_top_cube, show 2 * wMass2 / topMass ^ 2 = 2 * (wMass2 / topMass ^ 2) by ring,
    ratio_eq]
  ring

/-- **Colour never reads the top.** -/
theorem top_width_bound : PMFermionConstants.TopReading.TopWidthBound topWidth := by
  unfold PMFermionConstants.TopReading.TopWidthBound
  rw [top_width_value]
  have hv := JointConstants.vev_ratio_bounds.1
  have hw := ElectroweakBounds.weak_squared_bounds
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs1 : Real.sqrt 2 < 1.42 := by nlinarith [sqrt2_sq, hs0]
  have hlog := Real.log_two_lt_d9
  have hA : 1000 < vevRatio causalCoupling / (32 * Real.pi * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have : Real.pi * Real.sqrt 2 < 3.15 * 1.42 := mul_lt_mul'' hpi hs1 hpi0.le hs0.le
    nlinarith
  have h1 : (0.79 : ℝ) < 1 - weakSquared causalCoupling / 2 := by linarith [hw.2]
  have h2 : (0.62 : ℝ) < (1 - weakSquared causalCoupling / 2) ^ 2 := by nlinarith
  have h3 : (1.41 : ℝ) < 1 + weakSquared causalCoupling := by linarith [hw.1]
  have hB : (0.62 : ℝ) * 1.41 <
      (1 - weakSquared causalCoupling / 2) ^ 2 * (1 + weakSquared causalCoupling) :=
    mul_lt_mul'' h2 h3 (by norm_num) (by norm_num)
  have hAB := mul_lt_mul'' hA hB (by norm_num) (by norm_num)
  rw [E8Values.Delta_eq]
  push_cast
  nlinarith [hAB, hlog]

end PMElementaryParticlesDecay.TopWidth
