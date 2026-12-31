import HadronAction.HeldNucleon
import HadronAction.TotalPillars
import HadronAction.FieldPillars
import HadronAction.VacuumRoom

/-!
# Any three quarks: the six pillars of a baryon

Which kinds the three parts are is not read by most of what holds them. So the work on the nucleon goes over to Λ, Σ, Ξ, Δ and Ω.

| Pillar | For any three parts | Where |
| --- | --- | --- |
| Protocol | The three are one record by their colours, for any parts with a hold, each with its own hold (`held`) | here |
| Map, Toll | A part that leaves writes on the links, and to leave costs a link at least | `TotalPillars.read`. It asks for no kind |
| Margin, Governor | The mean number of links has a bound at all times, and far is rare | `TotalPillars.few_links`, `far_is_rare`. They ask for no kind |
| Capacity | The room is that of a closed whole. Three parts with one place in common move a finite part of the vacuum | `VacuumRoom.finite`, for each colour |

**Its field** (`bill_is`): `(S − K)/2` times the squares of the charges, and `K/2` times the square of the whole charge. **So at one place only the whole charge counts** (`together`): nothing for a neutral one, `S/2` for one unit and `2 S` for two.

**Hops and field** (`content`). With `σ/2` for each d less each u and `S = σ` the content is `σ/2 · ((d − u) + Q²)`. It is `σ/2` and `0` for the neutron and the proton (`nucleon`). For the four Δ it is `σ/2`, `0`, `σ/2`, `2 σ` from the charge two down to minus one (`delta`).

**By hand.** So the Δ with no charge and that with two cost the same, and two to three MeV are measured between them. With the parts not at one place the field gives them `0.2` MeV. So the four Δ are not in order yet.

**What is left for all of them** is no pillar of its own: the price of a link, the price of a flip (the Δ, and the wholes with spins alike), and what an s costs.

**Limits.** `VacuumRoom` is for three parts of one kind of hold in one state. With an s in it the three states differ, and the whole is no closed shell.
-/

noncomputable section
namespace HadronAction.AnyBaryon
open Matrix PersistenceMechanics.HeldRecord E8Action.Execution.MovingRecord HeldNucleon

/-! ## Protocol -/

section whole
variable (q : Fin 3 → LightParams) (c : ℝ)

def total : Matrix Whole Whole ℂ := both (recordGenerator (q 0).ε (q 0).m) (both (recordGenerator (q 1).ε (q 1).m) (both (recordGenerator (q 2).ε (q 2).m) ((c : ℂ) • exchange)))

def state : Whole → ℂ := pair (lightMode (q 0).ε (q 0).m) (pair (lightMode (q 1).ε (q 1).m) (pair (lightMode (q 2).ε (q 2).m) singlet))

def rate : ℂ := lightEnergy (q 0).ε (q 0).m + (lightEnergy (q 1).ε (q 1).m + (lightEnergy (q 2).ε (q 2).m + c * -3))

/-- **Three parts of any kind are one held record**, by any split of their colours. -/
theorem held {c : ℝ} (hc : c ≠ 0) {s : Colours → Bool} (some_in : cut s singlet ≠ 0) (some_out : cut s singlet ≠ singlet) :
    Held (total q c) (rate q c) (state q) fun x => s x.2.2.2 :=
  (((coloured hc some_in some_out).right (part_held (q 2)).there (part_held (q 2)).turns).right (part_held (q 1)).there (part_held (q 1)).turns).right (part_held (q 0)).there (part_held (q 0)).turns

/-- The nucleon is one of them. -/
theorem nucleon_is (n : HadronSubstrate.Nucleon) (p : HadronSubstrate.Quark → LightParams) : HeldNucleon.total n p c = total (fun i => p (n.content i)) c := rfl

end whole

/-! ## The field -/

/-- The bill of the field of three charges. -/
def bill (S K : ℚ) (q : Fin 3 → ℚ) : ℚ := ElectricSplit.cost (FieldPillars.shape S K) q / 2

/-- **The squares of the charges, and the square of the whole charge.** -/
theorem bill_is (S K : ℚ) (q : Fin 3 → ℚ) : bill S K q = (S - K) / 2 * ∑ i, q i ^ 2 + K / 2 * (∑ i, q i) ^ 2 := by
  simp [bill, ElectricSplit.cost, FieldPillars.shape, Fin.sum_univ_three]
  ring

/-- **At one place only the whole charge counts.** -/
theorem together (S : ℚ) (q : Fin 3 → ℚ) : bill S S q = S / 2 * (∑ i, q i) ^ 2 := by rw [bill_is]; ring

/-- Apart it is never less than that, if a pair costs no more than the two by themselves. -/
theorem apart {S K : ℚ} (h : K ≤ S) (q : Fin 3 → ℚ) : K / 2 * (∑ i, q i) ^ 2 ≤ bill S K q := by
  rw [bill_is]
  have : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- What hops and field give for `u` and `d` parts of these kinds, and `s` of the kind s. -/
def content (u d s : ℕ) : ℚ := E8Substrate.E8Values.sigma / 2 * ((d - u) + ((2 * u - d - s) / 3) ^ 2)

theorem nucleon : content 1 2 0 = E8Substrate.E8Values.sigma / 2 ∧ content 2 1 0 = 0 := by
  constructor <;> simp [content] <;> norm_num

theorem delta : content 3 0 0 = E8Substrate.E8Values.sigma / 2 ∧ content 2 1 0 = 0 ∧ content 1 2 0 = E8Substrate.E8Values.sigma / 2 ∧ content 0 3 0 = 2 * E8Substrate.E8Values.sigma := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [content] <;> ring

end HadronAction.AnyBaryon
