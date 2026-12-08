import PMElementaryParticles.CatalogueSelection
import PMFermionConstants.RowTemplate
import PMElementaryParticlesDecay.TopWidth

/-!
# The electron record is threshold stable

`CatalogueSelection.negative_threshold` reduces the stability of a negatively charged record to one
fact: every other negative colour-singlet object is heavier. This file proves that fact for the
electron from the FC rows and the E8 W mass, with no supplied ordering.

* **Which key is the electron.** `RowTemplate.leptonRowOf`: placed index 1 (key `(1,0)`) has no
  long branch, so it is the e row; index 0 is mu, index 2 is tau (`lepton_switches`,
  `MassHop.ladder_order`). `electronKey := Generation.key 1`.
* **The energies.** A charged-lepton record (either chirality, either conjugation) weighs its row:
  `e = 1` (`row_e`), `mu`, `tau` (`row_bounds`). A charged gauge mode (W) weighs
  `sqrt (wMassSquared causalCoupling 1)` (`TopWidth.wMass2`), in electron units. Every other entry
  (neutrinos, quarks, Z, H, photon, gluons) keeps an unspecified energy `other`, with only
  `0 ≤ other`: E8 gives no neutrino mass row, and coloured or neutral entries do not enter.
* **The cases** (`negative_matter`, by `decide`): a negative colour-singlet matter entry outside the
  electron's record is a mu or tau record; a negative boson is charged, so it is the W.
* `electron_threshold_stable`: `ThresholdStable` for the electron, for every such `other`.

Finals with coloured objects are composites (Hadrons); `ThresholdStable` is over isolated finals.
-/
noncomputable section
namespace PMElementaryParticlesDecay.ElectronThreshold
open PMElementaryParticles Catalogue CatalogueSelection PMFermionConstants.RowTemplate PMSubstrate

/-- The electron's generation key: placed index 1, the key with no long branch. -/
def electronKey : Generation := Generation.key 1

/-- The electron record's left entry. -/
def electron : Object := chargedLepton electronKey

/-- A charged-lepton record's mass: its row, in electron units. -/
def leptonMass (g : Generation) : ℝ := leptonRowValue (leptonRowOf (Generation.index g))

/-- The W mass in electron units. -/
def wMass : ℝ := Real.sqrt TopWidth.wMass2

/-- **The catalogue energy.** Charged-lepton records weigh their rows, charged gauge modes the W
mass; every other entry weighs `other`. -/
def catalogueEnergy (other : Object → ℝ) : Object → ℝ :=
  Sum.elim
    (fun m => if sameRecord (.inl m) (chargedLepton m.2.1 m.1) then leptonMass m.2.1
      else other (.inl m))
    (fun b => if (bosonLabels b).electric ≠ 0 then wMass else other (.inr b))

theorem one_le_row (r : LeptonRow) : 1 ≤ leptonRowValue r := by
  have h := (row_bounds r).1
  cases r <;> norm_num [rowBounds] at h <;> linarith

theorem electron_mass : leptonMass electronKey = 1 := by
  show leptonRowValue (leptonRowOf (Generation.index (Generation.key 1))) = 1
  rw [Generation.key_index]
  exact row_e

/-- Every key other than the electron's is the mu or the tau row. -/
theorem heavy_rows : ∀ g : Generation, g ≠ electronKey →
    leptonRowOf (Generation.index g) = .mu ∨ leptonRowOf (Generation.index g) = .tau := by
  decide +kernel

theorem heavy_mass (g : Generation) (hg : g ≠ electronKey) : 1 < leptonMass g := by
  unfold leptonMass
  rcases heavy_rows g hg with h | h <;> rw [h]
  · have h' := (row_bounds .mu).1
    norm_num [rowBounds] at h'
    linarith
  · have h' := (row_bounds .tau).1
    norm_num [rowBounds] at h'
    linarith

theorem one_lt_wMass2 : 1 < TopWidth.wMass2 := by
  have hw := PMConstants.ElectroweakBounds.weak_squared_bounds
  have hv := PMConstants.JointConstants.vev_ratio_bounds
  have hx : (481839 : ℝ) ^ 2 < (PMConstants.ElectroweakE8.vevRatio causalCoupling * 1) ^ 2 := by
    rw [mul_one]
    nlinarith [hv.1]
  have hp := mul_lt_mul'' hw.1 hx (by norm_num) (by positivity)
  show 1 < PMConstants.GaugeSpectrum.wMassSquared causalCoupling 1
  unfold PMConstants.GaugeSpectrum.wMassSquared PMConstants.ElectroweakE8.vev
  linarith

theorem one_lt_wMass : 1 < wMass := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) one_lt_wMass2
  rwa [Real.sqrt_one] at h

theorem energy_nonneg (other : Object → ℝ) (hother : ∀ o, 0 ≤ other o) :
    ∀ o, 0 ≤ catalogueEnergy other o := by
  rintro (m | b)
  · simp only [catalogueEnergy, Sum.elim_inl]
    split_ifs
    · unfold leptonMass
      linarith [one_le_row (leptonRowOf (Generation.index m.2.1))]
    · exact hother _
  · simp only [catalogueEnergy, Sum.elim_inr]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact hother _

theorem electron_energy (other : Object → ℝ) : catalogueEnergy other electron = 1 := by
  have h : sameRecord electron (chargedLepton electronKey false) := by decide +kernel
  show (if sameRecord electron (chargedLepton electronKey false) then leptonMass electronKey
    else other electron) = 1
  simp only [h, ↓reduceIte, electron_mass]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The negative colour-singlet matter entries outside the electron's record are mu and tau
records.** (The decision procedure is large: the instance size bound is raised.) -/
theorem negative_matter : ∀ (b : Bool) (g : Generation) (c : PMConstants.PacketGaugeActions.Channels),
    colourSinglet (.inl (b, g, c)) → (labels (.inl (b, g, c))).electric < 0 →
      ¬ sameRecord (.inl (b, g, c)) electron →
        sameRecord (.inl (b, g, c)) (chargedLepton g b) ∧ g ≠ electronKey := by
  decide +kernel

/-- **Every other negative colour-singlet object is heavier than the electron.** -/
theorem electron_lightest (other : Object → ℝ) : ∀ o, colourSinglet o →
    (labels o).electric < 0 → ¬ sameRecord o electron →
      catalogueEnergy other electron < catalogueEnergy other o := by
  rintro (⟨b, g, c⟩ | b) hc hq hr <;> rw [electron_energy]
  · obtain ⟨hs, hg⟩ := negative_matter b g c hc hq hr
    show 1 < (if sameRecord (.inl (b, g, c)) (chargedLepton g b) then leptonMass g
      else other (.inl (b, g, c)))
    simp only [hs, ↓reduceIte]
    exact heavy_mass _ hg
  · have hb : (bosonLabels b).electric ≠ 0 := ne_of_lt hq
    show 1 < (if (bosonLabels b).electric ≠ 0 then wMass else other (.inr b))
    simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte]
    exact one_lt_wMass

/-- **The electron record is threshold stable**: every allowed isolated final without the electron's
record weighs more than the electron, for every nonnegative energy of the unread entries. -/
theorem electron_threshold_stable (other : Object → ℝ) (hother : ∀ o, 0 ≤ other o) :
    ThresholdStable (catalogueEnergy other) electron :=
  negative_threshold _ electron (by decide +kernel) (energy_nonneg other hother)
    (electron_lightest other)

end PMElementaryParticlesDecay.ElectronThreshold
