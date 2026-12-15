import HadronAction.NucleonInterface
import HadronTransitions.Particle
import PMAtoms.Nucleus
import HadronConstants.NucleonBase

/-!
# The nucleus as a composite: `A` nucleon records, three nested systems

The nucleus is the second level of the tower (nucleon → nucleus → atom) and is read the way
`HadronAction.NucleonInterface` reads the nucleon: a `PersistenceMechanics.Execution.CompositeExecution`
of `A = Z + N` parts (each a nucleon's whole record), a binding Protocol, the record of the whole,
and an interface obeying Paper III's three nested rules. Each rule is one subsystem of the nucleus
(OVERVIEW, "The nucleus and the atom as three nested systems"):

* **N1 Link packing (Capacity Partitioning).** The binding's overhead is paid from the interface's
  capacity and the parts' slack (`CompositeExecution.Persists`). Existing terms: link counts and
  coordination (`NuclearCoordination`, `NuclearPacking3D`), alpha closures (`TwoLedger`,
  `alphaCount_eq_budget`), shell closures (`NuclearShells`, `ShellSystem`).
* **N2 Isospin record (Reversible Encoding).** The parts' charge labels are absolute (an eigenvalue
  with a zero, `NucleonInterface.nucleon_labels`), so the nucleus reads them exactly, not up to a
  shift (`nucleus_reads_charge`), and its total is `Z` (`nuclide_charge`). Existing terms: the
  `pp/pn/nn` link weights `πD ± σ/2` (`LinkWeights`), pairing (`TwoLedger`, odd-A `3/4`).
* **N3 Charge boundary (Impedance Matching).** Unlike the nucleon's colour, a nucleus with `Z ≠ 0`
  sends electric flux through every shell around it (`charged_nucleus_shells_carry`). The boundary
  is matched (source = load), so any incident flux is admissible (`matched_admissible`); the
  field's cost is the charge term (`NuclearFolding.e8ChargeCoupling`, `TwoLedger.chargeTerm`).

The whole's record carries persistence: decays and exits (`NuclearDecay`, `PersistenceSelection`).

Readings (as for the nucleon): the binding's overhead `ov`, its capacity `cap`, the binding
Protocol `b` and the whole `w` are inputs; this module fixes the structure, not the values.
-/

noncomputable section
open HadronAction HadronConstants HadronTransitions
namespace PMAtoms.NucleusInterface
open PersistenceMechanics.Execution PersistenceMechanics.UnitaryPillars
open PersistenceMechanics.PillarNecessity HadronSubstrate

/-- The catalogue charges of the two nucleons. -/
theorem nucleon_charges : Species.charge .proton = 1 ∧ Species.charge .neutron = 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A nucleon part's charge label: the proton's or the neutron's catalogue charge. -/
def nucleonLabel {A : ℕ} (isProton : Fin A → Bool) : Fin A → ℚ :=
  fun i => if isProton i then Species.charge .proton else Species.charge .neutron

/-- The parts of a nuclide, protons first. -/
def protonFirst (n : Nuclide) : Fin (n.Z + n.N) → Bool := fun i => decide (i.val < n.Z)

/-- **The nucleus's charge is `Z`**: the sum of its parts' absolute labels. -/
theorem nuclide_charge (n : Nuclide) : ∑ i, nucleonLabel (protonFirst n) i = n.Z := by
  rw [Fin.sum_univ_add]
  simp [nucleonLabel, protonFirst, nucleon_charges.1, nucleon_charges.2]

/-- **A matched boundary admits any incident flux.** -/
theorem matched_admissible (incident reserve : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible incident reserve 1 1 := by
  unfold PersistenceMechanics.ImpedanceMatching.Admissible
    PersistenceMechanics.ImpedanceMatching.reflected PersistenceMechanics.ImpedanceMatching.reflection
  simpa using hr

/-- **A charged nucleus carries flux in every shell around it** (Gauss; N3). -/
theorem charged_nucleus_shells_carry {A : ℕ} (isProton : Fin A → Bool) {ι κ : Type*}
    (s : Finset ι) (b : Finset κ) (a : ι → ℚ) (bdry : κ → ℚ)
    (hZ : ∑ i, nucleonLabel isProton i ≠ 0)
    (hinv : (∑ i, nucleonLabel isProton i) + ∑ i ∈ s, (a i - a i) + ∑ l ∈ b, bdry l = 0) :
    ∃ l ∈ b, bdry l ≠ 0 :=
  PersistenceMechanics.FluxShells.gauss_center s b _ a bdry hinv hZ

/-- The nucleus as a composite execution: nucleon records `part`, charge labels from `isProton`
relative to the part `r`, binding `b`, whole `w`; overhead `ov`, capacity `cap`, incident flux
`flux` on a matched boundary. -/
def nucleus {Q : Type*} {A : ℕ} (part : Fin A → AdmittedExecution ℝ UnitaryProtocol)
    (isProton : Fin A → Bool) (r : Fin A) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap flux reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) : CompositeExecution ℝ UnitaryProtocol Q A ℚ where
  part := part
  binding := b
  whole := w
  interface :=
    { overhead := ov
      overhead_nonneg := hov
      capacity := cap
      label := nucleonLabel isProton
      ref := r
      incident := flux
      reserve := reserve
      source := 1
      load := 1 }

/-- **The nucleus reads its charges exactly** (N2): any composite with the same reference, the same
differences and the same absolute reference label has these labels. -/
theorem nucleus_reads_charge {Q : Type*} {A : ℕ} (part : Fin A → AdmittedExecution ℝ UnitaryProtocol)
    (isProton : Fin A → Bool) (r : Fin A) (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap flux reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (d : CompositeExecution ℝ UnitaryProtocol Q A ℚ)
    (href : d.interface.ref = r)
    (hd : (nucleus part isProton r b ov hov cap flux reserve w).differences = d.differences)
    (habs : d.interface.label r = nucleonLabel isProton r) :
    d.interface.label = nucleonLabel isProton :=
  (CompositeExecution.reads_absolute (nucleus part isProton r b ov hov cap flux reserve w) d
    href.symm hd (by rw [href, habs]; rfl)).symm

/-- **The nucleus persists** given its nucleons, a coherent binding, enough capacity, a nonnegative
reserve and a persisting whole. -/
theorem nucleus_persists {Q : Type*} [ProtocolReading Q] {A : ℕ}
    (part : Fin A → AdmittedExecution ℝ UnitaryProtocol) (isProton : Fin A → Bool) (r : Fin A)
    (b : Q) (ov : ℝ) (hov : 0 ≤ ov) (cap flux reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol)
    (hp : ∀ i, (part i).Persists) (hw : w.Persists) (hb : ProtocolReading.Coherent b)
    (hcap : ov ≤ cap) (hr : 0 ≤ reserve) :
    (nucleus part isProton r b ov hov cap flux reserve w).Persists := by
  have hslack := CompositeExecution.slack_nonneg (nucleus part isProton r b ov hov cap flux reserve w) hp
  refine ⟨hp, hb, ?_, matched_admissible flux reserve hr, hw⟩
  show ov ≤ cap + _
  linarith

end PMAtoms.NucleusInterface
