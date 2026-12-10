import PMAtoms.Hydrogen
import PMHadrons.NucleonInterface
import PMHadrons.Particle

/-!
# Hydrogen as a composite: a neutral binding sends no flux out

The first atom as a `PersistenceMechanics.Execution.CompositeExecution`, one case before the general `System`
(PMAtoms TODO). Two parts: the electron's record (a light record, `MovingRecord.LightParams`) and
the proton's record (`p`; the nucleon's whole, `PMHadrons.NucleonInterface.nucleon`). Their
interface:

* Labels (`hydrogen_labels`). The parts carry charge `-1` and `+1` (`charges`). Charge is an
  absolute label (`NucleonInterface.nucleon_labels`), so with the proton as reference the labels
  are fixed, not only up to shift (`CompositeExecution.reads_absolute`). The total is `0`.
* Boundary (`neutral_shells_free`, `hydrogen_admissible`). With total charge `0`, Gauss forces no
  flux: zero flux on every shell satisfies every shell's invariance. A lone part has charge `±1`,
  so every shell around it carries flux (`lone_part_shells_carry`, `FluxShells.gauss_center`). The
  atom's incident flux is `0`, and the transfer is admissible for any nonnegative reserve.
* Overhead (`binding_in_one_line`). Reading: the binding's phase per tick is the ground level's
  Rydberg energy times the tick, `rydbergEnergy alpha m tau` (`Hydrogen`). With `alpha < 1`
  (`PMSubstrate.causalCoupling_bounds`) and the electron's own phase `m tau` within `pi`, it is
  below `pi / 2`: the binding fits in one line. The nucleon's binding needs more than ten
  (`NucleonInterface.nucleon_binding_capacity`).
* `hydrogen_persists`: the parts persist, the binding is coherent, the overhead fits the
  interface's capacity, the reserve is nonnegative and the whole persists.

Readings: the overhead is the ground binding's phase; the binding Protocol `b` and the whole `w`
are inputs (as for the nucleon).
-/

noncomputable section
namespace PMAtoms.HydrogenInterface
open PMAction.Execution PersistenceMechanics.Execution PMAction.Execution.MovingRecord PersistenceMechanics.UnitaryPillars
open PersistenceMechanics.PillarNecessity PMHadrons

/-- The electron's and the proton's charges. -/
theorem charges : Species.charge .electron = -1 ∧ Species.charge .proton = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The parts' charge labels: part `0` the electron, part `1` the proton. -/
def chargeLabel : Fin 2 → ℚ := ![Species.charge .electron, Species.charge .proton]

/-- **Hydrogen is neutral.** -/
theorem hydrogen_neutral : ∑ i, chargeLabel i = 0 := by
  rw [Fin.sum_univ_two]
  simp [chargeLabel, charges.1, charges.2]

/-- **A neutral source forces no flux**: zero flux on every shell satisfies every shell's
invariance. -/
theorem neutral_shells_free {ι κ : Type*} (s : Finset ι) (b : Finset κ) (a : ι → ℚ) :
    (∑ i, chargeLabel i) + ∑ i ∈ s, (a i - a i) + ∑ _l ∈ b, (0 : ℚ) = 0 := by
  rw [hydrogen_neutral]
  simp

/-- **A lone part forces flux in every shell**: each part has nonzero charge. -/
theorem lone_part_shells_carry (j : Fin 2) {ι κ : Type*} (s : Finset ι) (b : Finset κ)
    (a : ι → ℚ) (bdry : κ → ℚ)
    (hinv : chargeLabel j + ∑ i ∈ s, (a i - a i) + ∑ l ∈ b, bdry l = 0) :
    ∃ l ∈ b, bdry l ≠ 0 := by
  have hj : chargeLabel j ≠ 0 := by
    fin_cases j <;> simp [chargeLabel, charges.1, charges.2]
  exact PersistenceMechanics.FluxShells.gauss_center s b _ a bdry hinv hj

/-- **The binding fits in one line.** With `alpha < 1` and the electron's phase `m tau` within
`pi`, the ground binding's phase is below `pi`. -/
theorem binding_in_one_line (m τ : ℝ) (hm : 0 ≤ m) (hτ : 0 ≤ τ) (hmτ : m * τ ≤ Real.pi) :
    PMAtoms.rydbergEnergy PMConstants.Values.alpha m * τ < Real.pi := by
  obtain ⟨h0, h1⟩ := PMSubstrate.causalCoupling_bounds
  have ha : (PMConstants.Values.alpha) ^ 2 ≤ 1 := by
    show PMSubstrate.causalCoupling ^ 2 ≤ 1
    nlinarith
  have hmt : 0 ≤ m * τ := mul_nonneg hm hτ
  have e : PMAtoms.rydbergEnergy PMConstants.Values.alpha m * τ =
      PMConstants.Values.alpha ^ 2 * (m * τ) / 2 := by
    unfold PMAtoms.rydbergEnergy; ring
  have hle : PMConstants.Values.alpha ^ 2 * (m * τ) ≤ m * τ := by nlinarith
  rw [e]
  linarith [Real.pi_pos]

/-- Hydrogen as a composite execution: the electron's light record and the proton's record `p`,
binding `b`, whole `w`; overhead `ov` (reading: the ground binding's phase), capacity `cap`, the
charge labels with the proton as reference, no incident flux. -/
def hydrogen {Q : Type*} (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) :
    CompositeExecution ℝ UnitaryProtocol Q 2 ℚ where
  part := ![e.record τ hτ, p]
  binding := b
  whole := w
  interface :=
    { overhead := ov
      overhead_nonneg := hov
      capacity := cap
      label := chargeLabel
      ref := 1
      incident := 0
      reserve := reserve
      source := 1
      load := 1 }

/-- **Hydrogen's labels**: the electron's `-1`, the proton's `+1`, total `0`; any composite with
the same reference, the same differences and a proton reference of charge `1` has these labels. -/
theorem hydrogen_labels {Q : Type*} (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (d : CompositeExecution ℝ UnitaryProtocol Q 2 ℚ)
    (href : d.interface.ref = 1)
    (hd : (hydrogen e τ hτ p b ov hov cap reserve w).differences = d.differences)
    (habs : d.interface.label 1 = 1) :
    d.interface.label = chargeLabel ∧ ∑ i, chargeLabel i = 0 := by
  refine ⟨?_, hydrogen_neutral⟩
  have := CompositeExecution.reads_absolute (hydrogen e τ hτ p b ov hov cap reserve w) d
    href.symm hd (by rw [href, habs]; show chargeLabel 1 = 1; simp [chargeLabel, charges.2])
  exact this.symm

/-- **No flux out: hydrogen's boundary transfer is admissible.** -/
theorem hydrogen_admissible (reserve : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve 1 1 :=
  NucleonInterface.no_flux_admissible reserve 1 1 hr

/-- **Hydrogen persists** given its parts, a coherent binding and enough capacity. -/
theorem hydrogen_persists {Q : Type*} [ProtocolReading Q] (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (hpp : p.Persists) (hw : w.Persists)
    (hb : ProtocolReading.Coherent b) (he : lightEnergy e.ε e.m * τ ≤ Real.pi)
    (hcap : ov ≤ cap) (hr : 0 ≤ reserve) :
    (hydrogen e τ hτ p b ov hov cap reserve w).Persists := by
  have hpart : ∀ i, ((hydrogen e τ hτ p b ov hov cap reserve w).part i).Persists := by
    intro i
    fin_cases i
    · show (e.record τ hτ).Persists
      exact PMAction.Execution.RestExecution.restExecution_persists _
        (movingProtocol_coherent e.ε e.m _ e.hε _ _ e.hm) _ _ he
    · show p.Persists
      exact hpp
  have hslack := CompositeExecution.slack_nonneg _ hpart
  refine ⟨hpart, hb, ?_, hydrogen_admissible reserve hr, hw⟩
  show ov ≤ cap + _
  linarith

end PMAtoms.HydrogenInterface
