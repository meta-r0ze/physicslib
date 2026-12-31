import HadronAction.ElectricSplit
import E8Substrate.Impedance
import E8Substrate.E8Values

/-!
# The field of the three charges of a nucleon, by its six pillars

The system is what the three charges write on the links of light, and what it costs. The proton pays for it and the neutron nearly not. In the rows this has to be `σ/2` (HadronConstants `IsospinSteps`).

| Pillar | For the field | Where |
| --- | --- | --- |
| Protocol | At each place the field that goes out is the charge there, after each tick. A hop that does not write breaks this | `E8Action.LinkWorld.pulse_law`, `must_write` |
| Map | Far away the field reads the whole charge, one or none (`far`). Near by it reads how far apart the charges are (`apart`) | here |
| Margin | A pair costs no more than the two by themselves (`pair_below`). So the proton pays more than the neutron at each shape, between a sixth and a half of the price `S` of a unit charge (`between`) | here |
| Toll | **The price of a unit charge at a place, `S`.** At one place the proton has `S/2` and the neutron nothing (`together`). The rows ask for `S = σ` | `HadronConstants.IsospinSteps` asks for it |
| Governor | The bill of field and hops is one, and it is kept | `E8Action.OnePulse.field_refuses` |
| Capacity | Large numbers on a link are rare, so the bill is finite | `E8Action.LinkPillars.few_at_all_times` |

* `content`: **with `S = σ` at one place the two contents of the rows are there**: the hops give `−σ/2` and `+σ/2`, the field gives `σ/2` and `0`, and so the proton has `0` and the neutron `σ/2`. No quark needs a rule for one way only.
* `no_small`: **`α` times the room of a closed whole is no small number**: `α Δ²` is `13.49` to `13.50`, near to `Δ/π`. So that `σ/2` has no `α` in it is not against an electric source: the `α` of the charge and the size of the whole take each other away.

**By number** (`tools/nucleon_field.py`), with the three quarks as they move in the total of a nucleon, the strength `1/Z` and the length of a link from the radius of the proton: the proton pays `1.35` MeV more than the neutron, and `σ/2` is `1.28`. No number
was fitted for this. A smooth ball of charge of the same size gives `0.7`, for it leaves out what each quark pays for its own field.

**The exact price.** `S = σ` is a premise. By number a unit charge costs `3.7` MeV at a place, and `σ` is `2.6`, so the quarks are not always at one place, and `S` and `K` are not alike: this takes `0.5` MeV from `Σ⁻ − Σ⁺`. The magnetic part is left out.
-/

namespace HadronAction.FieldPillars
open HadronSubstrate ElectricSplit Finset

/-- One price `S` for a charge by itself and one price `K` for a pair. -/
def shape (S K : ℚ) (i j : Fin 3) : ℚ := if i = j then S else K

/-- The bill of the field: half of the square. -/
def bill (S K : ℚ) (n : Bool) (k : Fin 3) : ℚ := cost (shape S K) (fun i => (parts n k i).charge) / 2

/-! ## Map -/

/-- **Far away**: one for the proton and nothing for the neutron. -/
theorem far (k : Fin 3) : ∑ i, (parts false k i).charge = 1 ∧ ∑ i, (parts true k i).charge = 0 := by
  fin_cases k <;> simp [parts, Fin.sum_univ_three, Quark.charge_up, Quark.charge_down] <;> norm_num

/-- **The two bills**, for each place of the odd quark. -/
theorem bills (S K : ℚ) (k : Fin 3) : bill S K false k = S / 2 ∧ bill S K true k = (S - K) / 3 := by
  fin_cases k <;> simp [bill, cost, shape, parts, Fin.sum_univ_three, Quark.charge_up, Quark.charge_down] <;> constructor <;> ring

/-- **The neutron reads if its charges are apart.** -/
theorem apart (S K : ℚ) (k : Fin 3) : bill S K true k = 0 ↔ K = S := by
  rw [(bills S K k).2]; constructor <;> intro h <;> linarith

/-! ## Margin -/

/-- **A pair costs no more than the two by themselves**, if no field has a negative cost. -/
theorem pair_below {S K : ℚ} (square : ∀ q, 0 ≤ cost (shape S K) q) : K ≤ S := by
  have h := square ![1, -1, 0]
  simp [cost, shape, Fin.sum_univ_three] at h
  linarith

/-- **The proton pays more, at each shape**: at least a sixth and at most a half of `S`. -/
theorem between {S K : ℚ} (square : ∀ q, 0 ≤ cost (shape S K) q) (alike : 0 ≤ K) (k : Fin 3) :
    S / 6 ≤ bill S K false k - bill S K true k ∧ bill S K false k - bill S K true k ≤ S / 2 := by
  have h := pair_below square
  rw [(bills S K k).1, (bills S K k).2]
  constructor <;> linarith

/-! ## Toll -/

/-- **At one place** the proton has half the price of a unit, and the neutron nothing. -/
theorem together (S : ℚ) (k : Fin 3) : bill S S false k = S / 2 ∧ bill S S true k = 0 := by
  rw [(bills S S k).1, (bills S S k).2]; simp

/-- **Hops and field give the two contents of the rows**, with `σ` for a unit charge. The hops are those of `OddQuark`: `σ/2` for each d less each u. -/
theorem content (k : Fin 3) :
    let s : ℚ := E8Substrate.E8Values.sigma
    s / 2 * (1 - 2) + bill s s false k = 0 ∧ s / 2 * (2 - 1) + bill s s true k = s / 2 := by
  intro s
  rw [(together s k).1, (together s k).2]
  constructor <;> ring

/-- **`α` times the room of a closed whole is no small number.** -/
theorem no_small : (13.49 : ℝ) < (E8Substrate.E8Values.Delta : ℝ) ^ 2 / E8Substrate.geometricIndex ∧ (E8Substrate.E8Values.Delta : ℝ) ^ 2 / E8Substrate.geometricIndex < (13.50 : ℝ) := by
  have g := E8Substrate.geometricIndex_bounds
  have p : 0 < E8Substrate.geometricIndex := by linarith [g.1]
  rw [E8Substrate.E8Values.Delta_eq, lt_div_iff₀ p, div_lt_iff₀ p]
  push_cast
  constructor <;> linarith [g.1, g.2]

end HadronAction.FieldPillars
