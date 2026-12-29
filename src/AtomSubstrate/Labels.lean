import AtomSubstrate.Nucleus

/-! # Absolute charge from the constituents -/
namespace AtomSubstrate
open HadronSubstrate

/-- The catalogue charges of the two nucleons. -/
theorem nucleon_charges : Composite.proton.electric = 1 ∧ Composite.neutron.electric = 0 :=
  ⟨Composite.proton_labels.1, Composite.neutron_labels.1⟩

/-- A nucleon part's charge label: the proton's or the neutron's catalogue charge. -/
def nucleonLabel {A : ℕ} (isProton : Fin A → Bool) : Fin A → ℚ :=
  fun i => if isProton i then Composite.proton.electric else Composite.neutron.electric

/-- The parts of a nuclide, protons first. -/
def protonFirst (n : Nuclide) : Fin (n.Z + n.N) → Bool := fun i => decide (i.val < n.Z)

/-- **The nucleus's charge is `Z`**: the sum of its parts' absolute labels. -/
theorem nuclide_charge (n : Nuclide) : ∑ i, nucleonLabel (protonFirst n) i = n.Z := by
  rw [Fin.sum_univ_add]
  simp [nucleonLabel, protonFirst, nucleon_charges.1, nucleon_charges.2]

/-- The electron's catalogue charge. -/
theorem electron_charge : (ParticleAction.Catalogue.labels (ParticleAction.CatalogueSelection.chargedLepton Composite.light)).electric = -1 := by decide +kernel

/-- An atom's charge labels: part `0` the nucleus (`Z`), parts `1..Z` the electrons. -/
def atomLabel (Z : ℕ) : Fin (Z + 1) → ℚ :=
  fun i => if i = 0 then (Z : ℚ) else (ParticleAction.Catalogue.labels (ParticleAction.CatalogueSelection.chargedLepton Composite.light)).electric

/-- **An atom with `Z` electrons is neutral** (A3). -/
theorem atom_neutral (Z : ℕ) : ∑ i, atomLabel Z i = 0 := by
  rw [Fin.sum_univ_succ]
  have h : ∀ j : Fin Z, atomLabel Z j.succ = -1 := fun j => by
    simp [atomLabel, Fin.succ_ne_zero, electron_charge]
  simp only [h]
  simp [atomLabel]

end AtomSubstrate
