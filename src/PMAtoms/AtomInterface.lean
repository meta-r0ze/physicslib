import PMAtoms.NucleusInterface
import E8Action.Execution.MovingRecord

/-!
# The atom as a composite: the nucleus record and `Z` electrons, three nested systems

The third level of the tower, read as the nucleon and the nucleus are: a
`PersistenceMechanics.Execution.CompositeExecution` of `Z + 1` parts. Part `0` is the nucleus's
whole record (`NucleusInterface.nucleus`), parts `1..Z` are electron light records
(`MovingRecord.LightParams`). Each of Paper III's three nested rules is one subsystem of the atom
(OVERVIEW, "The nucleus and the atom as three nested systems"):

* **A1 Shell capacity (Capacity Partitioning).** The binding's overhead is paid from the
  interface's capacity and the electrons' slack. Existing terms: shell and orbital capacities
  `2n²`, `2(2l+1)` (`Shells`), the Pauli cloud (`ElectronCloud`), the fill (`Aufbau`).
* **A2 Configuration record (Reversible Encoding).** The labels are read relative to the nucleus:
  charge is absolute, so the atom reads them exactly (`atom_labels`; the nucleus's `Z` is
  `NucleusInterface.nuclide_charge`). Existing terms: the spin record of the shell (`HundRule`,
  same-spin pairs as `PersistenceMechanics.PairStates`).
* **A3 Neutral boundary (Impedance Matching).** With `Z` electrons the total charge is `0`
  (`atom_neutral`), so no flux crosses the atom's boundary and the transfer is admissible
  (`atom_admissible`). Existing terms: the binding ladder `−R/n²` (`Hydrogen`), the contact share
  of a spin flip (`Hyperfine`); screening is open (TODO).

`hydrogen` (`HydrogenInterface`) is the case `Z = 1`.

Readings: the binding's overhead, capacity, Protocol and the whole are inputs, as for the nucleon
and the nucleus.
-/

noncomputable section
open HadronAction HadronConstants HadronTransitions
namespace PMAtoms.AtomInterface
open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord
open PersistenceMechanics.UnitaryPillars PersistenceMechanics.PillarNecessity HadronSubstrate

/-- The electron's catalogue charge. -/
theorem electron_charge : Species.charge .electron = -1 := by decide +kernel

/-- An atom's charge labels: part `0` the nucleus (`Z`), parts `1..Z` the electrons. -/
def atomLabel (Z : ℕ) : Fin (Z + 1) → ℚ :=
  fun i => if i = 0 then (Z : ℚ) else Species.charge .electron

/-- **An atom with `Z` electrons is neutral** (A3). -/
theorem atom_neutral (Z : ℕ) : ∑ i, atomLabel Z i = 0 := by
  rw [Fin.sum_univ_succ]
  have h : ∀ j : Fin Z, atomLabel Z j.succ = -1 := fun j => by
    simp [atomLabel, Fin.succ_ne_zero, electron_charge]
  simp only [h]
  simp [atomLabel]

/-- The atom as a composite execution: the nucleus record `nuc`, the electrons `e`, binding `b`,
whole `w`; overhead `ov`, capacity `cap`, labels relative to the nucleus, no incident flux. -/
def atom {Q : Type*} (Z : ℕ) (nuc : AdmittedExecution ℝ UnitaryProtocol) (e : Fin Z → LightParams)
    (τ : ℝ) (hτ : 0 < τ) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) : CompositeExecution ℝ UnitaryProtocol Q (Z + 1) ℚ where
  part i := if h : i = 0 then nuc else (e (i.pred h)).record τ hτ
  binding := b
  whole := w
  interface :=
    { overhead := ov
      overhead_nonneg := hov
      capacity := cap
      label := atomLabel Z
      ref := 0
      incident := 0
      reserve := reserve
      source := 1
      load := 1 }

/-- **The atom reads its labels exactly** (A2): with the nucleus as reference and its charge `Z`
absolute, equal differences give the atom's labels, and they sum to `0`. -/
theorem atom_labels {Q : Type*} (Z : ℕ) (nuc : AdmittedExecution ℝ UnitaryProtocol)
    (e : Fin Z → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q) (ov : ℝ) (hov : 0 ≤ ov)
    (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol)
    (d : CompositeExecution ℝ UnitaryProtocol Q (Z + 1) ℚ) (href : d.interface.ref = 0)
    (hd : (atom Z nuc e τ hτ b ov hov cap reserve w).differences = d.differences)
    (habs : d.interface.label 0 = Z) :
    d.interface.label = atomLabel Z ∧ ∑ i, atomLabel Z i = 0 := by
  refine ⟨?_, atom_neutral Z⟩
  have := CompositeExecution.reads_absolute (atom Z nuc e τ hτ b ov hov cap reserve w) d
    href.symm hd (by rw [href, habs]; show atomLabel Z 0 = Z; simp [atomLabel])
  exact this.symm

/-- **No flux out: the atom's boundary transfer is admissible** (A3). -/
theorem atom_admissible (reserve : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve 1 1 :=
  NucleusInterface.matched_admissible 0 reserve hr

/-- **The atom persists** given its nucleus, electrons within one line each, a coherent binding,
enough capacity, a nonnegative reserve and a persisting whole. -/
theorem atom_persists {Q : Type*} [ProtocolReading Q] (Z : ℕ) (nuc : AdmittedExecution ℝ UnitaryProtocol)
    (e : Fin Z → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q) (ov : ℝ) (hov : 0 ≤ ov)
    (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol) (hn : nuc.Persists)
    (hw : w.Persists) (hb : ProtocolReading.Coherent b)
    (he : ∀ j, lightEnergy (e j).ε (e j).m * τ ≤ Real.pi) (hcap : ov ≤ cap) (hr : 0 ≤ reserve) :
    (atom Z nuc e τ hτ b ov hov cap reserve w).Persists := by
  have hpart : ∀ i, ((atom Z nuc e τ hτ b ov hov cap reserve w).part i).Persists := by
    intro i
    show (if h : i = 0 then nuc else (e (i.pred h)).record τ hτ).Persists
    split_ifs with h
    · exact hn
    · exact E8Action.Execution.RestExecution.restExecution_persists _
        (movingProtocol_coherent (e (i.pred h)).ε (e (i.pred h)).m _ (e (i.pred h)).hε _ _
          (e (i.pred h)).hm) _ _ (he _)
  have hslack := CompositeExecution.slack_nonneg _ hpart
  refine ⟨hpart, hb, ?_, atom_admissible reserve hr, hw⟩
  show ov ≤ cap + _
  linarith

end PMAtoms.AtomInterface
