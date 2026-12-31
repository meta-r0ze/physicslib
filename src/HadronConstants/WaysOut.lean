import HadronConstants.IsospinSteps

/-!
# Which hadrons have a way out that keeps the labels

A whole lasts if no products with the same labels cost less than it (`E8Transitions.OpenOrClosed`: held if closed, gone if open). Here this is asked of the rows of `SpinFlip`, for ways in which each quark keeps its kind and one new pair is made, or more. **This is the Margin of a hadron in its decay.**

| Whole | Lightest products with its labels | Over the products | |
| --- | --- | --- | --- |
| Λ | N K | below by `597` | closed (`lambda`) |
| Σ | Λ π | below by `125` | closed (`sigma`) |
| Ξ | Λ K | below by `511` | closed (`xi`) |
| Ω | Ξ K | below by `254` | closed (`omega`) |
| Δ | N π | above by `338` | open (`delta`) |
| Σ* | Λ π | above by `265` | open (`sigmaStar`) |
| Ξ* | Ξ π | above by `120` | open (`xiStar`) |
| ρ | π π | above by `946` | open (`rho`) |
| K* | K π | above by `510` | open (`kaonStar`) |
| φ | K K | above by `113` | open (`phi`) |

In electron masses, for the mean over the charges. **All ten go as they are seen to go**: the first four last until a quark changes its kind, and the last six are gone at once. No measured number is put in.

A pion is the lightest whole of all, and a kaon the lightest with an s, so they have no such way.

**What it rests on.** The rows read the price of a flip and the price of an s, and both are premises (SCOPE). So this is a test of the two prices, and the six open ones are open because of the flip.

**Limits.** The bill is for wholes at rest. How fast an open one goes asks for a coupling and is not here. The Σ with no charge goes to a Λ and light, and the kinds are kept there too, but no pair is made.
-/

noncomputable section
namespace HadronConstants.WaysOut
open Real E8Substrate SpinFlip
open IsospinSteps hiding nucleon

/-- The row of a kaon with the pair of spins against each other. -/
def kaon : ℝ := meson 0 (-3) 0 1

theorem line_is : 135.08 < HadronSubstrate.Units.line ∧ HadronSubstrate.Units.line < 135.1 := by
  have l : HadronSubstrate.Units.line = π * 43 := by simp [HadronSubstrate.Units.line, E8Values.Delta_eq]
  rw [l]; constructor <;> linarith [pi_gt_d6, pi_lt_d6]

theorem step_is : 342.58 < strangeStep ∧ strangeStep < 342.6 := by
  have g := geometricIndex_bounds
  unfold strangeStep; rw [E8Values.sigma_eq]
  constructor <;> push_cast <;> linarith [g.1, g.2]

theorem pion_is : 270 < pion ∧ pion < 270.2 := by
  have p := CompositeMasses.pionPlus_value
  have z := CompositeMasses.pion0_value
  unfold pion; constructor <;> linarith [p.1, p.2, z.1, z.2]

/-- The price of a line for one light and one s. -/
theorem line_ratio : 86.61 < HadronSubstrate.Units.line * strangeRatio ∧ HadronSubstrate.Units.line * strangeRatio < 86.66 := by
  obtain ⟨a, b⟩ := line_is
  obtain ⟨c, d⟩ := ratio_is
  constructor <;> nlinarith

/-- The price of a line for two s. -/
theorem line_ratio_sq : 55.5 < HadronSubstrate.Units.line * strangeRatio ^ 2 ∧ HadronSubstrate.Units.line * strangeRatio ^ 2 < 55.6 := by
  obtain ⟨a, b⟩ := line_ratio
  obtain ⟨c, d⟩ := ratio_is
  rw [pow_two, ← mul_assoc]
  constructor <;> nlinarith

theorem kaon_is : 939 < kaon ∧ kaon < 941 := by
  have := line_is; have := step_is; have := pion_is; have := line_ratio
  unfold kaon; rw [kaon_eq]
  constructor <;> linarith

/-! ## Closed -/

theorem lambda : baryon (-3) 0 0 1 < nucleon + kaon := by
  have := step_is; have := kaon_is
  rw [lambda_eq]; linarith

theorem sigma : baryon 1 (-4) 0 1 < baryon (-3) 0 0 1 + pion ∧ baryon 1 (-4) 0 1 < nucleon + kaon := by
  have := line_is; have := step_is; have := pion_is; have := line_ratio; have := kaon_is
  rw [lambda_eq, sigma_eq]; constructor <;> linarith

theorem xi : baryon 0 (-4) 1 2 < baryon (-3) 0 0 1 + kaon ∧ baryon 0 (-4) 1 2 < nucleon + 2 * kaon := by
  have := line_is; have := step_is; have := line_ratio; have := line_ratio_sq; have := kaon_is
  rw [lambda_eq, xi_eq]; constructor <;> linarith

theorem omega : baryon 0 0 3 3 < baryon 0 (-4) 1 2 + kaon ∧ baryon 0 0 3 3 < baryon (-3) 0 0 1 + 2 * kaon ∧ baryon 0 0 3 3 < nucleon + 3 * kaon := by
  have := line_is; have := step_is; have := line_ratio; have := line_ratio_sq; have := kaon_is
  rw [omega_eq, lambda_eq, xi_eq]; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ## Open -/

theorem delta : nucleon + pion < baryon 3 0 0 0 := by
  have := line_is; have := pion_is
  rw [delta_eq]; linarith

theorem sigmaStar : baryon (-3) 0 0 1 + pion < baryon 1 2 0 1 := by
  have := line_is; have := pion_is; have := line_ratio
  rw [sigmaStar_eq, lambda_eq]; linarith

theorem xiStar : baryon 0 (-4) 1 2 + pion < baryon 0 2 1 2 := by
  have := pion_is; have := line_ratio; have := xiStar_minus_xi
  linarith

theorem rho : 2 * pion < meson 1 0 0 0 := by
  have := line_is; have := pion_is
  rw [rho_eq]; linarith

theorem kaonStar : kaon + pion < meson 0 1 0 1 := by
  have := pion_is; have := line_ratio; have := kstar_minus_kaon
  unfold kaon; linarith

theorem phi : 2 * kaon < meson 0 0 1 2 := by
  have := line_is; have := step_is; have := pion_is; have := line_ratio_sq; have := kaon_is
  rw [phi_eq]; linarith

/-! ## The charges of a Δ and of a pair -/

/-- **Three light quarks with all spins alike follow the rule of the nucleon**: the masses and the price of the spin together give the factor `1 − 2 x` for any kinds. So a d for a u is `σ` here too, as `HadronAction.AnyBaryon.delta` has it. -/
theorem delta_step {k m r X : ℝ} (hm : m ≠ 0) {a b c : Kind} (la : light r a = 1) (lb : light r b = 1) (lc : light r c = 1) :
    more X a + more X b + more X c + (pair k m r X a b + pair k m r X a c + pair k m r X b c) = 3 * k + (more X a + more X b + more X c) * (1 - 2 * (k / m)) := by
  simp only [pair, la, lb, lc]; field_simp; ring


/-- What the quarks give to a pair, for the spins against each other: three units, at three times the price of a baryon. `a` is the light one. -/
def quarks (x r X : ℝ) (a : Kind) : ℝ := more X a - 9 * x * r * (1 - more X a)

/-- **The d of a kaon in place of its u**, by the rule of `IsospinSteps`. **By hand**: this is `14.6` electrons. With `S/2 = 2.5` for the charge it leaves `6.2` MeV, and with the nine returns of a pion `2.9`. Measured are `3.93`. So the rule does not hold for a kaon, and the price of a flip in a pair is where to look. -/
theorem kaon_step {X : ℝ} (rule : X * (1 - 2 * share) = E8Values.sigma) :
    quarks share strangeRatio X .d - quarks share strangeRatio X .u = X * (1 + 9 * share * strangeRatio) ∧
    14.59 < X * (1 + 9 * share * strangeRatio) ∧ X * (1 + 9 * share * strangeRatio) < 14.62 := by
  obtain ⟨a, b⟩ := share_is
  obtain ⟨c, d⟩ := ratio_is
  rw [E8Values.sigma_eq] at rule
  have h : 0 < 1 - 2 * share := by linarith
  have e : X = 5 / (1 - 2 * share) := by rw [eq_div_iff h.ne', rule]; norm_num
  have lo : 0.6412 * 0.16542 < strangeRatio * share := by nlinarith
  have hi : strangeRatio * share < 0.6414 * 0.16543 := by nlinarith
  refine ⟨by simp only [quarks, more]; ring, ?_, ?_⟩
  · rw [e, div_mul_eq_mul_div, lt_div_iff₀ h]; nlinarith
  · rw [e, div_mul_eq_mul_div, div_lt_iff₀ h]; nlinarith

/-- **For a pion the quarks take no part.** A `u` with an anti-`d` weighs as much as the mean of the two pairs of a kind, to first order. So all of its step is electric. -/
theorem pion_step (X : ℝ) : more X .u + more X .d = (more X .u + more X .u + (more X .d + more X .d)) / 2 := by simp only [more]; ring

end HadronConstants.WaysOut
