import PMAtoms.Hydrogen
import PMAtoms.AtomInterface

/-!
# Hydrogen as a composite: a neutral binding sends no flux out

The first atom, the case `Z = 1` of `AtomInterface.atom`. Two parts: the proton's record (`p`, the
nucleon's whole, `HadronAction.NucleonInterface.nucleon`; part `0`, the reference) and the electron's
record (a light record, `MovingRecord.LightParams`; part `1`). Their interface:

* Labels (`hydrogen_labels`). The parts carry charge `+1` and `-1` (`charges`). Charge is an
  absolute label (`NucleonInterface.nucleon_labels`), so with the proton as reference the labels
  are fixed, not only up to shift (`AtomInterface.atom_labels`). The total is `0`.
* Boundary (`neutral_shells_free`, `hydrogen_admissible`). With total charge `0`, Gauss forces no
  flux: zero flux on every shell satisfies every shell's invariance. A lone part has charge `±1`,
  so every shell around it carries flux (`lone_part_shells_carry`, `FluxShells.gauss_center`). The
  atom's incident flux is `0`, and the transfer is admissible for any nonnegative reserve.
* Overhead (`binding_in_one_line`). Reading: the binding's phase per tick is the ground level's
  Rydberg energy times the tick, `rydbergEnergy alpha m tau` (`Hydrogen`). With `alpha < 1`
  (`E8Substrate.causalCoupling_bounds`) and the electron's own phase `m tau` within `pi`, it is
  below `pi / 2`: the binding fits in one line. The nucleon's binding needs more than ten
  (`NucleonInterface.nucleon_binding_capacity`).
* `hydrogen_persists`: the parts persist, the binding is coherent, the overhead fits the
  interface's capacity, the reserve is nonnegative and the whole persists.

Readings: the overhead is the ground binding's phase; the binding Protocol `b` and the whole `w`
are inputs (as for the nucleon).
-/

noncomputable section
open HadronAction HadronConstants HadronTransitions
namespace PMAtoms.HydrogenInterface
open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord PersistenceMechanics.UnitaryPillars
open PersistenceMechanics.PillarNecessity HadronSubstrate

/-- The electron's and the proton's charges. -/
theorem charges : Species.charge .electron = -1 ∧ Species.charge .proton = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The parts' charge labels: part `0` the proton, part `1` the electron (`AtomInterface.atomLabel 1`). -/
def chargeLabel : Fin 2 → ℚ := AtomInterface.atomLabel 1

/-- **Hydrogen is neutral.** -/
theorem hydrogen_neutral : ∑ i, chargeLabel i = 0 := AtomInterface.atom_neutral 1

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
    fin_cases j <;> simp [chargeLabel, AtomInterface.atomLabel, AtomInterface.electron_charge]
  exact PersistenceMechanics.FluxShells.gauss_center s b _ a bdry hinv hj

/-- **The binding fits in one line.** With `alpha < 1` and the electron's phase `m tau` within
`pi`, the ground binding's phase is below `pi`. -/
theorem binding_in_one_line (m τ : ℝ) (hm : 0 ≤ m) (hτ : 0 ≤ τ) (hmτ : m * τ ≤ Real.pi) :
    PMAtoms.rydbergEnergy E8Constants.Values.alpha m * τ < Real.pi := by
  obtain ⟨h0, h1⟩ := E8Substrate.causalCoupling_bounds
  have ha : (E8Constants.Values.alpha) ^ 2 ≤ 1 := by
    show E8Substrate.causalCoupling ^ 2 ≤ 1
    nlinarith
  have hmt : 0 ≤ m * τ := mul_nonneg hm hτ
  have e : PMAtoms.rydbergEnergy E8Constants.Values.alpha m * τ =
      E8Constants.Values.alpha ^ 2 * (m * τ) / 2 := by
    unfold PMAtoms.rydbergEnergy; ring
  have hle : E8Constants.Values.alpha ^ 2 * (m * τ) ≤ m * τ := by nlinarith
  rw [e]
  linarith [Real.pi_pos]

/-- Hydrogen as a composite execution: `AtomInterface.atom` at `Z = 1`, with the proton's record
`p`, the electron `e`, binding `b`, whole `w`; overhead `ov` (reading: the ground binding's phase),
capacity `cap`. -/
def hydrogen {Q : Type*} (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) :
    CompositeExecution ℝ UnitaryProtocol Q 2 ℚ :=
  AtomInterface.atom 1 p (fun _ => e) τ hτ b ov hov cap reserve w

/-- **Hydrogen's labels**: the proton's `+1`, the electron's `-1`, total `0`; any composite with
the same reference, the same differences and a proton reference of charge `1` has these labels. -/
theorem hydrogen_labels {Q : Type*} (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (d : CompositeExecution ℝ UnitaryProtocol Q 2 ℚ)
    (href : d.interface.ref = 0)
    (hd : (hydrogen e τ hτ p b ov hov cap reserve w).differences = d.differences)
    (habs : d.interface.label 0 = 1) :
    d.interface.label = chargeLabel ∧ ∑ i, chargeLabel i = 0 :=
  AtomInterface.atom_labels 1 p (fun _ => e) τ hτ b ov hov cap reserve w d href hd
    (by simpa using habs)

/-- **No flux out: hydrogen's boundary transfer is admissible.** -/
theorem hydrogen_admissible (reserve : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve 1 1 :=
  AtomInterface.atom_admissible reserve hr

/-- **Hydrogen persists** given its parts, a coherent binding and enough capacity. -/
theorem hydrogen_persists {Q : Type*} [ProtocolReading Q] (e : LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : AdmittedExecution ℝ UnitaryProtocol) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (hpp : p.Persists) (hw : w.Persists)
    (hb : ProtocolReading.Coherent b) (he : lightEnergy e.ε e.m * τ ≤ Real.pi)
    (hcap : ov ≤ cap) (hr : 0 ≤ reserve) :
    (hydrogen e τ hτ p b ov hov cap reserve w).Persists :=
  AtomInterface.atom_persists 1 p (fun _ => e) τ hτ b ov hov cap reserve w hpp hw hb
    (fun _ => he) hcap hr

end PMAtoms.HydrogenInterface
