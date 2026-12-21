import Mathlib.Tactic
import ParticleAction.SubstrateLedger
import E8Action.WeakVertex
import E8Constants.BaryonNumber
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

end Composite

/-- Up and down quarks, the only flavors a nucleon uses. -/
inductive Quark
  | up | down
  deriving DecidableEq, Repr

namespace Quark

/-- The weak sign of the flavor's channel: `0` up, `1` down. -/
def sign : Quark → Fin 2
  | .up => 0
  | .down => 1

/-- The flavor as a first-generation catalogue constituent on colour axis `c` (`Composite`). -/
def object (q : Quark) (c : Fin 3) : ParticleAction.Catalogue.Object :=
  Composite.quark Composite.light q.sign c

/-- Charge from the EP catalogue labels (`Catalogue.labels`), not a table. -/
def charge (q : Quark) : ℚ := (ParticleAction.Catalogue.labels (q.object 0)).electric

/-- Baryon number from the EP catalogue labels. -/
def baryon (q : Quark) : ℚ := (ParticleAction.Catalogue.labels (q.object 0)).baryon

@[simp] theorem charge_up : charge .up = 2 / 3 := by decide +kernel
@[simp] theorem charge_down : charge .down = -1 / 3 := by decide +kernel
@[simp] theorem baryon_eq (q : Quark) : baryon q = 1 / 3 := by cases q <;> decide +kernel

/-- The Paper V protocol corresponding to a quark flavor. -/
def toProtocol : Quark → ParticleAction.ProtocolInventory.BaseProtocol
  | .up => .up
  | .down => .down

/-- The quark charge is exactly Paper V's protocol charge. -/
theorem charge_eq_protocol (q : Quark) :
    charge q = ParticleAction.ProtocolInventory.BaseProtocol.charge (toProtocol q) := by
  cases q <;> norm_num [charge_up, charge_down, toProtocol, ParticleAction.ProtocolInventory.BaseProtocol.charge, ParticleAction.ProtocolInventory.BaseProtocol.leptonAxis, ParticleAction.ProtocolInventory.BaseProtocol.positiveSign, E8Constants.Hypercharge.electric, E8Constants.CarrierRepresentation.blAxis, E8Constants.CarrierRepresentation.t3Sign]

end Quark

/-- The two base nucleon systems. -/
inductive Nucleon
  | proton | neutron
  deriving DecidableEq, Repr

namespace Nucleon

/-- Quark content by colour slot: proton `uud`, neutron `udd`. -/
def content : Nucleon → Fin 3 → Quark
  | .proton => fun i => if i = 2 then .down else .up
  | .neutron => fun i => if i = 0 then .up else .down

end Nucleon

namespace Composite

/-- Generate both catalogues from the same ordered slots used by the execution. -/
def proton : Composite := List.ofFn fun i => (Nucleon.content .proton i).object i
def neutron : Composite := List.ofFn fun i => (Nucleon.content .neutron i).object i

theorem proton_slots : proton = [u 0, u 1, d 2] := rfl
theorem neutron_slots : neutron = [u 0, d 1, d 2] := rfl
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
namespace Nucleon

/-- The same content as a list, for display/lemmas. -/
def contentList (n : Nucleon) : List Quark := [content n 0, content n 1, content n 2]

/-- Confinement uses one quark of each colour. -/
def colourContent : List (Fin 3) := List.finRange 3

/-- Charge summed over the three colour slots. -/
def charge (n : Nucleon) : ℚ := ∑ i : Fin 3, Quark.charge (content n i)

/-- Baryon number summed over the three colour slots. -/
def baryon (n : Nucleon) : ℚ := ∑ i : Fin 3, Quark.baryon (content n i)

/-- The actual substrate channel for colour slot `i` holding flavor `q`. -/
def slotChannel (i : Fin 3) (q : Quark) : E8Constants.PacketGaugeActions.Channels :=
  .inl (i, q.sign)

/-- **The substrate charge generator agrees with the quark charge on each slot.** -/
theorem Q_slotChannel (i : Fin 3) (q : Quark) :
    ParticleAction.ChargeProtocols.Q (slotChannel i q) = (Quark.charge q : ℂ) := by
  cases q <;> simp [slotChannel, Quark.sign, ParticleAction.ChargeProtocols.Q_eval, Quark.charge_up,
    Quark.charge_down]

/-- **A nucleon's charge is the sum of three actual substrate channel charges.** -/
theorem charge_eq_channels (n : Nucleon) :
    (∑ i : Fin 3, (Quark.charge (content n i) : ℂ)) =
      ∑ i : Fin 3, ParticleAction.ChargeProtocols.Q (slotChannel i (content n i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Q_slotChannel]

/-- **Three colour slots give baryon number one**: each colour axis carries `1/3`. -/
theorem baryon_from_three_colours :
    (∑ i : Fin 3, E8Constants.BaryonNumber.axisB (Fin.succ i)) = 1 := by
  simp [E8Constants.BaryonNumber.axisB, E8Constants.CarrierRepresentation.blAxis,
    Fin.succ_ne_zero]

theorem colour_singlet_slots : (Finset.univ : Finset (Fin 3)).card = 3 := rfl

/-- Two spin states per nucleon, the trace of the PM-2 chiral projector. -/
def spinStates : ℕ := 2

theorem spinStates_eq_trace : (spinStates : ℂ) = E8Action.WeakVertex.PL.trace := by
  rw [E8Action.WeakVertex.PL_trace]
  norm_num [spinStates]

/-- Third component of isospin. -/
def isospin3 : Nucleon → ℚ
  | .proton => 1 / 2
  | .neutron => -1 / 2

/-- The Paper V protocols occupied by a nucleon (three confined quarks). -/
def protocols (n : Nucleon) : List ParticleAction.ProtocolInventory.BaseProtocol :=
  (contentList n).map Quark.toProtocol

theorem proton_quarks : contentList .proton = [.up, .up, .down] := by
  simp [contentList, content]

theorem neutron_quarks : contentList .neutron = [.up, .down, .down] := by
  simp [contentList, content]

theorem proton_charge : charge .proton = 1 := by
  simp [charge, content, Fin.sum_univ_three]
  norm_num

theorem neutron_charge : charge .neutron = 0 := by
  simp [charge, content, Fin.sum_univ_three]
  norm_num

theorem baryon_one (n : Nucleon) : baryon n = 1 := by
  cases n <;> simp [baryon]

/-- The nucleon as a composite of catalogue objects (`Composite`). -/
def toComposite : Nucleon → Composite
  | .proton => Composite.proton
  | .neutron => Composite.neutron

/-- **The nucleon's labels are its composite's.** -/
theorem labels_eq_composite (n : Nucleon) :
    charge n = (toComposite n).electric ∧ baryon n = (toComposite n).baryon := by
  cases n
  · exact ⟨proton_charge.trans Composite.proton_labels.1.symm,
      (baryon_one _).trans Composite.proton_labels.2.1.symm⟩
  · exact ⟨neutron_charge.trans Composite.neutron_labels.1.symm,
      (baryon_one _).trans Composite.neutron_labels.2.1.symm⟩

theorem colour_length : colourContent.length = 3 := rfl

theorem spin_states : spinStates = 2 := rfl

theorem isospin_gap : isospin3 .proton - isospin3 .neutron = 1 := by
  norm_num [isospin3]

theorem proton_neutron_distinct : Nucleon.proton ≠ Nucleon.neutron := by decide

theorem charge_gap : charge .proton - charge .neutron = 1 := by
  rw [proton_charge, neutron_charge]; norm_num

theorem protocols_length (n : Nucleon) : (protocols n).length = 3 := by
  cases n <;> rfl

end Nucleon

/-- A nucleon together with its spin state: the basic system placed in a nucleus. -/
structure NucleonSystem where
  nucleon : Nucleon
  spin : Fin 2
  deriving DecidableEq, Repr

/-- A proton system: any spin state of the `uud` nucleon. -/
abbrev ProtonSystem := { s : NucleonSystem // s.nucleon = .proton }

/-- A neutron system: any spin state of the `udd` nucleon. -/
abbrev NeutronSystem := { s : NucleonSystem // s.nucleon = .neutron }

end HadronSubstrate
