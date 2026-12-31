import HadronConstants.SpinFlip
import HadronAction.OddQuark

/-!
# What makes the neutron heavier: three parts and not one

The row of the neutron has the content `σ/2`, and that of the proton has none. The hops of the quarks do not say this. They say `+σ/2` for d and `−σ/2` for u (`HadronAction.OddQuark`), so `σ` for a d in place of a u (`one_for_other`).
**So the `σ/2` between the two rows is `σ` less `σ/2`.** Here this is held against two other pairs, with an s in them.

**The three parts.**

| Part | n less p | Σ⁻ less Σ⁺ | Ξ⁻ less Ξ⁰ |
| --- | --- | --- | --- |
| A d is heavier than a u by `X` | `X` | `2 X` | `X` |
| A heavier quark pays less for its spin (`SpinFlip`: the price goes as one over the masses). `x` is the unit price over the mass of a light quark | `−2 x X` | `(4 r − 2) x X` | `4 r x X` |
| Electric: a quark by itself `S`, a pair `K` | `−(S + 2 K)/6` | `(K − S)/3` | `(4 K − S)/6` |

* `masses`, `electric`: these three rows, for all numbers.
* `alike`: if a quark by itself and a pair cost the same, the electric part is `−K/2`, `0`, `K/2`.
* `nucleon`: **if the quarks give `σ` and the electric part takes `σ/2`, the row of the neutron is as it was.** No value changes.
* `sigma_is`, `xi_is`: **then the two others follow with no new number: `15.63` to `15.66` and `13.13` to `13.16` electrons.** This is `7.99` and `6.72` MeV.

**By hand, against what is measured**: `7.99` against `8.08 ± 0.08` MeV, and `6.72` against `6.85 ± 0.21`. The content `σ/2` as one cost of a d, and nothing for a u, gives `4.00` and `2.72`, so it fails. Their sum rule alone (`ColemanGlashow`) is
no test, since each rule of this kind keeps it. That each of them fits is one.
Numbers from the lattice of the strong force tell the parts apart (arXiv:1406.4088). Without electricity they have `2.52`, `8.09` and `5.53` MeV, and here it is `2.56`, `7.99` and `5.44`. For electricity they have `−1.00`, `0` and `1.14`, and here it is
`−1.28`, `0` and `1.28`.

**What is not derived.**
* That the quarks give `σ` after the spin has its share, and not before. If `X` is `σ` itself, the Σ comes out at `5.3` MeV, and this fails.
* **Why the electric part is `σ/2`, exactly.** By number the field of the three charges gives `1.35` MeV for the `1.28` (`HadronAction.FieldPillars`). There the quarks are not always at one place, so `S` and `K` are not alike, and `0.5` MeV of the Σ goes.
* The price of a flip is a premise (SCOPE). That it goes as one over both masses is not (`E8Transitions.SpinShare`). It is taken to first order in `X`.

The rule needs no reading of the clock one way only (`OddQuark`, c), and no reserve (`HadronAction.ClockReserve`), and it holds for wholes with an s.
-/

noncomputable section
namespace HadronConstants.IsospinSteps
open Real E8Substrate ParticleAction.MassHop ParticleAction.StrangeLine HadronAction.JointRoutine

/-- The three light kinds. -/
inductive Kind | u | d | s

/-- How much heavier than the mean of u and d. -/
def more (X : ℝ) : Kind → ℝ | .u => -X/2 | .d => X/2 | .s => 0

/-- The mass of a light quark over its own mass. -/
def light (r : ℝ) : Kind → ℝ | .u => 1 | .d => 1 | .s => r

/-- The charges of the carriers (`E8Constants.Hypercharge.electric`). -/
def charge : Kind → ℝ | .u => (E8Constants.Hypercharge.electric false true : ℚ) | .d => (E8Constants.Hypercharge.electric false false : ℚ) | .s => (E8Constants.Hypercharge.electric false false : ℚ)

theorem charges : charge .u = 2 / 3 ∧ charge .d = -(1 / 3) ∧ charge .s = -(1 / 3) := by
  simp only [charge, E8Constants.Hypercharge.electric, E8Constants.CarrierRepresentation.blAxis, E8Constants.CarrierRepresentation.t3Sign]
  norm_num

/-- The price of a pair for one unit of spin: one over both masses, to first order in `X`. -/
def pair (k m r X : ℝ) (a b : Kind) : ℝ := k * light r a * light r b * (1 - (more X a * light r a + more X b * light r b) / m)

/-- Two of a kind with the spins alike, and one other: the units of spin are `1`, `−2`, `−2`. -/
def mass (k m r X : ℝ) (a b : Kind) : ℝ := 2 * more X a + more X b + pair k m r X a a - 4 * pair k m r X a b

/-- The electric cost: `S` for a quark by itself and `K` for a pair. -/
def field (S K : ℝ) (a b : Kind) : ℝ := S / 2 * (2 * charge a ^ 2 + charge b ^ 2) + K * (charge a ^ 2 + 2 * charge a * charge b)

/-- **A d for a u is `σ`**, by the steps of the clock. -/
theorem one_for_other (c : Fin 3) : HadronAction.OddQuark.pays (fun x => (x : ℚ)) (downL c) (downR c) - HadronAction.OddQuark.pays (fun x => (x : ℚ)) (upL c) (upR c) = (E8Values.sigma : ℚ) := by
  rw [(HadronAction.OddQuark.pays_is _ c).1, (HadronAction.OddQuark.pays_is _ c).2, E8Values.sigma_eq]; norm_num

/-- **The part of the masses and of the spin.** The neutron is `ddu`, the proton `uud`, Σ⁻ `dds`, Σ⁺ `uus`, Ξ⁻ `ssd`, Ξ⁰ `ssu`. -/
theorem masses {k m r X : ℝ} (hm : m ≠ 0) :
    mass k m r X .d .u - mass k m r X .u .d = X * (1 - 2 * (k / m)) ∧
    mass k m r X .d .s - mass k m r X .u .s = X * (2 - 2 * (k / m) + 4 * r * (k / m)) ∧
    mass k m r X .s .d - mass k m r X .s .u = X * (1 + 4 * r * (k / m)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mass, pair, more, light] <;> field_simp <;> ring

/-- **The electric part.** -/
theorem electric (S K : ℝ) :
    field S K .d .u - field S K .u .d = -(S + 2 * K) / 6 ∧
    field S K .d .s - field S K .u .s = (K - S) / 3 ∧
    field S K .s .d - field S K .s .u = (4 * K - S) / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [field, charges.1, charges.2.1, charges.2.2] <;> ring

theorem alike (K : ℝ) :
    field K K .d .u - field K K .u .d = -K / 2 ∧ field K K .d .s - field K K .u .s = 0 ∧ field K K .s .d - field K K .s .u = K / 2 := by
  obtain ⟨a, b, c⟩ := electric K K
  exact ⟨by rw [a]; ring, by rw [b]; ring, by rw [c]; ring⟩

/-- The unit price of a spin over the mass of a light quark. -/
def share : ℝ := E8Action.PairSubRecord.unitPrice E8Action.PairSubRecord.quarkPairStates HadronSubstrate.Units.line 1 1 / SpinFlip.lightPart

theorem share_is : 0.16542 < share ∧ share < 0.16543 := by
  have p := CompositeMasses.proton_value
  have n := CompositeMasses.neutron_value
  have a := pi_gt_d6
  have b := pi_lt_d6
  have l : HadronSubstrate.Units.line = π * 43 := by simp [HadronSubstrate.Units.line, E8Values.Delta_eq]
  have q : 0 < SpinFlip.lightPart := by unfold SpinFlip.lightPart; linarith [p.1, n.1]
  unfold share
  rw [SpinFlip.baryon_unit, l, lt_div_iff₀ q, div_lt_iff₀ q]
  unfold SpinFlip.lightPart
  constructor <;> linarith [p.1, p.2, n.1, n.2]

theorem ratio_is : 0.6412 < SpinFlip.strangeRatio ∧ SpinFlip.strangeRatio < 0.6414 := by
  have p := CompositeMasses.proton_value
  have n := CompositeMasses.neutron_value
  have g := geometricIndex_bounds
  have s : SpinFlip.strangeRatio = SpinFlip.lightPart / (SpinFlip.lightPart + 5 / 2 * geometricIndex) := by
    unfold SpinFlip.strangeRatio; rw [SpinFlip.strangeShare_eq]; unfold strangeStep; rw [E8Values.sigma_eq]; norm_num
  have q : 0 < SpinFlip.lightPart + 5 / 2 * geometricIndex := by unfold SpinFlip.lightPart; linarith [p.1, n.1, g.1]
  rw [s, lt_div_iff₀ q, div_lt_iff₀ q]
  unfold SpinFlip.lightPart
  constructor <;> linarith [p.1, p.2, n.1, n.2, g.1, g.2]

/-- **The neutron less the proton is `σ/2` again**, if the quarks give `σ` and the electric part takes half of it. -/
theorem nucleon {X K x : ℝ} (quarks : X * (1 - 2 * x) = E8Values.sigma) (el : K = E8Values.sigma) :
    X * (1 - 2 * x) + -K / 2 = (E8Values.sigma : ℝ) / 2 := by rw [quarks, el]; ring

/-- **Σ⁻ less Σ⁺, with no new number.** -/
theorem sigma_is {X : ℝ} (quarks : X * (1 - 2 * share) = E8Values.sigma) :
    15.63 < X * (2 - 2 * share + 4 * SpinFlip.strangeRatio * share) ∧ X * (2 - 2 * share + 4 * SpinFlip.strangeRatio * share) < 15.66 := by
  obtain ⟨a, b⟩ := share_is
  obtain ⟨c, d⟩ := ratio_is
  rw [E8Values.sigma_eq] at quarks
  have h : 0 < 1 - 2 * share := by linarith
  have e : X = 5 / (1 - 2 * share) := by rw [eq_div_iff h.ne', quarks]; norm_num
  have lo : 0.6412 * 0.16542 < SpinFlip.strangeRatio * share := by nlinarith
  have hi : SpinFlip.strangeRatio * share < 0.6414 * 0.16543 := by nlinarith
  rw [e, div_mul_eq_mul_div, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

/-- **Ξ⁻ less Ξ⁰, with no new number.** -/
theorem xi_is {X K : ℝ} (quarks : X * (1 - 2 * share) = E8Values.sigma) (el : K = E8Values.sigma) :
    13.13 < X * (1 + 4 * SpinFlip.strangeRatio * share) + K / 2 ∧ X * (1 + 4 * SpinFlip.strangeRatio * share) + K / 2 < 13.16 := by
  have s := sigma_is quarks
  have e : X * (1 + 4 * SpinFlip.strangeRatio * share) = X * (2 - 2 * share + 4 * SpinFlip.strangeRatio * share) - X * (1 - 2 * share) := by ring
  rw [e, quarks, el, E8Values.sigma_eq]
  push_cast
  constructor <;> linarith [s.1, s.2]

/-- **If the step of a quark is `σ` before the spin takes its share, the Σ comes out too light**, below `10.5` electrons. -/
theorem not_before : (E8Values.sigma : ℝ) * (2 - 2 * share + 4 * SpinFlip.strangeRatio * share) < 10.5 := by
  obtain ⟨a, b⟩ := share_is
  obtain ⟨c, d⟩ := ratio_is
  rw [E8Values.sigma_eq]
  push_cast
  nlinarith

end HadronConstants.IsospinSteps
