import ParticleAction.CatalogueSelection

/-!
# Composites on the EP catalogue

A composite is a list of EP catalogue objects, its constituents (`Composite`). Its additive labels
are the sums of the constituents' catalogue labels (`Catalogue.labels`): `electric`, `baryon`,
`lepton`. No charge, baryon or lepton table is written here.

A quark constituent is a catalogue matter entry on a colour channel (`quark`): a generation key,
a weak sign (`0`: up, `1`: down), a colour axis and a conjugation. The first generation is placed
index 1 (`ParticleAction.MassHop.ladder_order`), the strange key placed index 0 (FC `RowTemplate`, s row).

`colourCount`: per colour axis, quarks minus antiquarks. `ColourNeutral`: every axis has the same
count, the zero colour weight of the constituents (`rgb` for a baryon, `c cbar` for a meson). The
colour-singlet state over that content is the composite's (Hadrons `NucleonInterface`,
`three_parts_total_readable`).

The named composites are comparison labels: `proton` (`uud`), `neutron` (`udd`), `pionPlus`
(`u dbar`), `pion0` (`u ubar`, one component of the neutral pion's content), `kaonPlus` (`u sbar`),
`kaon0` (`d sbar`), and `lambda0` (`uds`), the first composite outside the proposed ledgers; `deltaPlusPlus` (`uuu`)
and `deltaMinus` (`ddd`). Their labels and colour neutrality are checked by `decide`.
-/

noncomputable section
namespace HadronSubstrate
open ParticleAction Catalogue

/-- A composite: its constituents, as EP catalogue objects. -/
abbrev Composite := List Object

namespace Composite

/-- A quark constituent: generation key `g`, weak sign `s` (`0` up, `1` down), colour axis `c`,
conjugation `anti`. -/
def quark (g : E8Substrate.Generation) (s : Fin 2) (c : Fin 3) (anti : Bool := false) : Object :=
  .inl (anti, g, .inl (c, s))

/-- The first generation's key (placed index 1). -/
def light : E8Substrate.Generation := E8Substrate.Generation.key 1
/-- The strange key (placed index 0 of the down family). -/
def strange : E8Substrate.Generation := E8Substrate.Generation.key 0

def u (c : Fin 3) : Object := quark light 0 c
def d (c : Fin 3) : Object := quark light 1 c
def ubar (c : Fin 3) : Object := quark light 0 c true
def dbar (c : Fin 3) : Object := quark light 1 c true
def sbar (c : Fin 3) : Object := quark strange 1 c true
def s (c : Fin 3) : Object := quark strange 1 c

/-- Total electric label. -/
def electric (x : Composite) : ℚ := (x.map fun o => (labels o).electric).sum
/-- Total baryon label. -/
def baryon (x : Composite) : ℚ := (x.map fun o => (labels o).baryon).sum
/-- Total lepton label. -/
def lepton (x : Composite) : ℚ := (x.map fun o => (labels o).lepton).sum

/-- One constituent's colour count on axis `k`: `+1` for a quark on `k`, `-1` for an antiquark. -/
def colourOn (k : Fin 3) : Object → ℤ
  | .inl (anti, _, .inl (c, _)) => if c = k then (if anti then -1 else 1) else 0
  | .inl (anti, _, .inr (.inl (c, _))) => if c = k then (if anti then -1 else 1) else 0
  | _ => 0

/-- Quarks minus antiquarks on colour axis `k`. -/
def colourCount (x : Composite) (k : Fin 3) : ℤ := (x.map (colourOn k)).sum

/-- Zero colour weight: every colour axis has the same count. -/
def ColourNeutral (x : Composite) : Prop := ∀ k k' : Fin 3, colourCount x k = colourCount x k'

instance (x : Composite) : Decidable (ColourNeutral x) :=
  inferInstanceAs (Decidable (∀ k k' : Fin 3, colourCount x k = colourCount x k'))

def proton : Composite := [u 0, u 1, d 2]
def neutron : Composite := [u 0, d 1, d 2]
def pionPlus : Composite := [u 0, dbar 0]
def pion0 : Composite := [u 0, ubar 0]
def kaonPlus : Composite := [u 0, sbar 0]
def kaon0 : Composite := [d 0, sbar 0]
/-- `uds`, the comparison label Λ: the first composite outside the six proposed ledgers. -/
def lambda0 : Composite := [u 0, d 1, s 2]
/-- Δ⁺⁺ (`uuu`) and Δ⁻ (`ddd`): the decuplet's isospin ends. -/
def deltaPlusPlus : Composite := [u 0, u 1, u 2]
def deltaMinus : Composite := [d 0, d 1, d 2]

theorem proton_labels : proton.electric = 1 ∧ proton.baryon = 1 ∧ proton.lepton = 0 := by
  decide +kernel
theorem neutron_labels : neutron.electric = 0 ∧ neutron.baryon = 1 ∧ neutron.lepton = 0 := by
  decide +kernel
theorem pionPlus_labels : pionPlus.electric = 1 ∧ pionPlus.baryon = 0 ∧ pionPlus.lepton = 0 := by
  decide +kernel
theorem pion0_labels : pion0.electric = 0 ∧ pion0.baryon = 0 ∧ pion0.lepton = 0 := by
  decide +kernel
theorem kaonPlus_labels : kaonPlus.electric = 1 ∧ kaonPlus.baryon = 0 ∧ kaonPlus.lepton = 0 := by
  decide +kernel
theorem kaon0_labels : kaon0.electric = 0 ∧ kaon0.baryon = 0 ∧ kaon0.lepton = 0 := by
  decide +kernel

theorem lambda0_labels : lambda0.electric = 0 ∧ lambda0.baryon = 1 ∧ lambda0.lepton = 0 := by
  decide +kernel
theorem proton_neutral : ColourNeutral proton := by decide +kernel
theorem lambda0_neutral : ColourNeutral lambda0 := by decide +kernel
theorem neutron_neutral : ColourNeutral neutron := by decide +kernel
theorem pionPlus_neutral : ColourNeutral pionPlus := by decide +kernel
theorem pion0_neutral : ColourNeutral pion0 := by decide +kernel
theorem deltaPlusPlus_labels :
    deltaPlusPlus.electric = 2 ∧ deltaPlusPlus.baryon = 1 ∧ deltaPlusPlus.lepton = 0 := by
  decide +kernel
theorem deltaMinus_labels :
    deltaMinus.electric = -1 ∧ deltaMinus.baryon = 1 ∧ deltaMinus.lepton = 0 := by
  decide +kernel
theorem deltaPlusPlus_neutral : ColourNeutral deltaPlusPlus := by decide +kernel
theorem deltaMinus_neutral : ColourNeutral deltaMinus := by decide +kernel
theorem kaonPlus_neutral : ColourNeutral kaonPlus := by decide +kernel
theorem kaon0_neutral : ColourNeutral kaon0 := by decide +kernel

end Composite
end HadronSubstrate
