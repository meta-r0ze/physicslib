import PMElementaryParticles.RecordCoordinates
import PMSubstrate.Channels
import PMKAutomaton.Machine.GluedRegister

/-!
# The finite channel code as signed-axis vectors

`labelIndex c = 2*axis + sign`.  For the **vector** glue class of one `D₄`
sector the minimal vectors are `±2 e_axis` in the doubled coordinates of
`PMSubstrate.Channels.boxVec`.  This file defines that explicit coordinate map
on the active-false part of `Channels` and proves its norm and glue class.

The active-true half is not assigned to a second class here: the vector-class
coordinate formula has no signed-axis form on either spinor class.  That
second-class map is the missing object named in the docs.
-/

noncomputable section
namespace PMElementaryParticles.ChannelVectors

open PMSubstrate.Channels
open PMElementaryParticles.RecordCoordinates
open PMElementaryParticles.ControlledGluedRegister
open PMElementaryParticles.ProtocolInventory

/-- The axis as a `Fin 4`. -/
def axisIndex (c : PMConstants.PacketGaugeActions.Channels) : Fin 4 :=
  ⟨axis c, by unfold axis; have := (labelIndex c).isLt; omega⟩

/-- Doubled-coordinate vector `sign * 2 e_axis`, aligned with
`GluedRegister.carrier 0` (even sign positive, odd sign negative). -/
def vectorCoord (c : PMConstants.PacketGaugeActions.Channels) : Fin 4 → ℤ :=
  fun i => if i = axisIndex c then (if signBit c then -2 else 2) else 0

/-- The active-true class is the triality image of the vector coordinate, with the
colour labels kept colour-covariant. Colour permutations act as one orthogonal map
on the internal `D4` that both walls share, but triality does not commute with the
swaps that move axis 3: its matrix has a `-1` in the axis-3 column. Taking the bare
image would give the left colour-2 carrier the opposite isospin sign to colours 0
and 1, so the left-right pair joined by an E8 root would be `(s, 1 - s)` for colour 2
only. Negating the axis-3 image restores it (`EPLabelGen.colour_preserves_all_pairs`).
The negation stays in the same spinor class. -/
def spinorCoord (c : PMConstants.PacketGaugeActions.Channels) : Fin 4 → ℤ :=
  if axisIndex c = 3 then -PMElementaryParticles.GluedRegister.triality (vectorCoord c)
  else PMElementaryParticles.GluedRegister.triality (vectorCoord c)

theorem vectorCoord_eq_carrier (c : PMConstants.PacketGaugeActions.Channels) :
    vectorCoord c = PMElementaryParticles.GluedRegister.carrier 0 (labelIndex c) := by
  revert c
  decide +kernel

/-- The full channel coordinate: vector class when inactive, triality image
when active. Quark carriers (colour axes) are negated relative to the lepton axis.
That orientation is forced by `PMConstants.SectorLinks.links_iff_yukawa`: the up and
neutrino hops are carried by one link field and the down and electron hops by its
conjugate, so the up-quark mass link must be the neutrino's E8 link and the down-quark
link the electron's (`EPLabelGen.links_follow_sector_links`). Without the negation the
up quark would share the electron's link. -/
def channelCoord (c : PMConstants.PacketGaugeActions.Channels) : Fin 4 → ℤ :=
  if axisIndex c = 0 then (if active c then spinorCoord c else vectorCoord c)
  else -(if active c then spinorCoord c else vectorCoord c)

theorem channelCoord_norm4 (c : PMConstants.PacketGaugeActions.Channels) :
    norm4 (channelCoord c) = 4 := by
  revert c
  decide +kernel

theorem channelCoord_glueClass (c : PMConstants.PacketGaugeActions.Channels) :
    glueClass (channelCoord c) = if active c then 2 else 1 := by
  revert c
  decide +kernel

theorem channelCoord_injective : Function.Injective channelCoord := by
  decide +kernel

theorem channelCoord_image_card :
    (Finset.univ.image channelCoord).card = 16 := by
  decide +kernel

theorem vectorCoord_norm4 (c : PMConstants.PacketGaugeActions.Channels) :
    norm4 (vectorCoord c) = 4 := by
  unfold vectorCoord norm4
  rw [Finset.sum_eq_single (axisIndex c)]
  · by_cases h : signBit c <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem vectorCoord_glueClass (c : PMConstants.PacketGaugeActions.Channels)
    (hc : active c = false) :
    glueClass (vectorCoord c) = 1 := by
  revert c
  decide +kernel

/-- On the active-false labels the signed-axis coordinate is injective. -/
theorem vectorCoord_injective_on_activeFalse :
    ∀ (c d : PMConstants.PacketGaugeActions.Channels),
      active c = false → active d = false → vectorCoord c = vectorCoord d → c = d := by
  decide +kernel

theorem activeFalse_card :
    (Finset.univ.filter fun c : PMConstants.PacketGaugeActions.Channels =>
      active c = false).card = 8 := by
  decide +kernel

/-- The map agrees with `labelRecord`: axis zero is the lepton axis and the
sign bit is the second coordinate. -/
theorem vectorCoord_axis_sign (c : PMConstants.PacketGaugeActions.Channels) :
    (axisIndex c).val = axis c ∧
      (vectorCoord c (axisIndex c) = if signBit c then -2 else 2) := by
  constructor
  · rfl
  · simp [vectorCoord]

end PMElementaryParticles.ChannelVectors
