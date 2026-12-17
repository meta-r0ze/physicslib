import ParticleSubstrate.SubstrateSchedule
import ParticleAction.Transfer.HalfTurnMixing
import ParticleTransfer.KronSeries
import ParticleTransfer.TransferGraph
import E8Substrate.CapacityBarbier
import ParticleSubstrate.Interface

/-!
# `π` as a length and as an aperture: one Ohmic law for every mixing element

The node-crossing paths use `π` as an impedance (a unit boundary, `VubSeriesPath`, `KronSeries`;
the envelopes `env w = πw + χ` of the removed unbased envelope candidate; the node's capacity term `πΔ` in `Z_geo`). The
in-cycle mixing needs `π/N` as an admittance (`ParticleAction.Transfer.HalfTurnMixing`). Both follow from Ohm's geometric
law, conductance = aperture / length (`ohmic`), once it is said which way the transfer crosses the
half-turn.

* **Along a boundary: `π` is a length.** Barbier gives a width-`w` envelope a boundary of length
  `πw` (`E8Substrate.Capacity.barbier`: the half-turn of directions times the width). A transfer
  that runs along it, through a unit aperture, has conductance `1/(πw)` (`boundary_element`); this is
  the boundary of `|V_ub|` and the envelopes of `Z_geo` and `|V_cb|`.
* **Through the refresh: `π` is an aperture.** The weak refresh is the sign exchange, a half-turn
  (`CarrierActions.same_axis_iff`); the transfer it carries passes through that half-turn of
  directions rather than along a boundary. Shared equally (Closure,
  `HandoffAdmittance.closure_one_price`) over the `N` type-preserving channels in parallel, each gets
  aperture `π/N` at unit length, conductance `π/N` (`channel_element`), and together they carry the
  whole half-turn (`channels_total`).

The aperture evaluations are π/14 and π/10. On the omitted chart lepton 12 is a jump
(`LeptonRoutes.one_leg_chart`), which is not continuous, so `in_cycle_share` does not apply to it.
π/10 there rests on the named premise whole-jump conductance (ParticleTransfer TODO).

The `π` in both roles is one quantity, the measure of Barbier's half-turn of directions
(`half_turn_measure`): a boundary is that measure times a width (`boundary_is_measure_times_width`),
and the refresh, a half-turn, sweeps the same measure as its aperture (`aperture_share`).

Premises (cited PM readings; the normalization and aperture readings of the earlier candidate
follow from the second):
1. **Equal share across orbits: Closure.** `equal_share_from_closure` uses invariance under every
   permutation of the channels, Closure's label-blind price (`HandoffAdmittance.closure_one_price`,
   the same reading that gives the gravitational handoff `α`). The lattice symmetry alone does not
   give it: in the automorphisms of one `D₄` sector that keep its vector and spinor carriers
   (`W(D₄)` with the Hadamard map of `E8Substrate.ChannelSymmetry`, order 384), the stabilizer of the
   lepton axis (order 48) has two orbits on the 14 quark channels, sizes 6 and 8.
2. **Interface-limited conduction: PM-4.** The in-cycle transfer is the continuous, adjacent mode
   (`in_cycle_is_boundary_conduction`, from `ParticleAction.NodeBoundary.mode_continuous_iff`), PM-4's boundary
   conduction, which is interface-limited (`PersistenceMechanics.InformationTransfer`): its
   conductance is the interface measure over the thickness (`interfaceConductance`). The interface
   is the unit-width boundary, Barbier length `π`, the same boundary the node paths run along
   (`across_along_dual`: along it `1/π`, across it `π`); its thickness is one cell. So the channels
   together carry `π` (the old normalization reading), through the half-turn (the old aperture
   reading), and each gets `π/N` (`in_cycle_share`).

The lepton jump application is the named premise above.
-/

namespace ParticleTransfer.HalfTurnAperture

/-- Ohm's geometric law: conductance of an element of given aperture and length. -/
noncomputable def ohmic (aperture length : ℝ) : ℝ := aperture / length

theorem boundary_element (w : ℝ) : ohmic 1 (Real.pi * w) = 1 / (Real.pi * w) := rfl

theorem unit_boundary_in_vub : ohmic 1 (Real.pi * 1) = 1 / Real.pi := by
  simp [ohmic]

theorem channel_element (N : ℕ) : ohmic (Real.pi / N) 1 = Real.pi / N := by
  simp [ohmic]

theorem channels_total (N : ℕ) (hN : 0 < N) :
    ∑ _i : Fin N, ohmic (Real.pi / N) 1 = Real.pi := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [ohmic, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open ParticleSubstrate.SubstrateSchedule

/-- Read both apertures directly on one service chart. The eight
class-one services occur in both readings. Equal sharing and the
choice of transfer using each share remain separate. -/
theorem refresh_shares {o : Choice} (C : VectorChart o) (s : Fin 2) (h : o s = 2) :
    ohmic (Real.pi / (((Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
      C.key (s,v) ∉ C.axisBooking).card + (classServices o s 1).card : ℕ) : ℝ)) 1 =
        Real.pi / 14 ∧
    ohmic (Real.pi / (((Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
      C.key (s,v) ∈ C.axisBooking).card + (classServices o s 1).card : ℕ) : ℝ)) 1 =
        Real.pi / 10 := by
  rw [(C.channels s h).1, (C.channels s h).2]
  norm_num [ohmic]

theorem in_cycle_quark :
    ohmic (Real.pi / ((Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
      E8Constants.CarrierRepresentation.onLepton v = false).card +
        Fintype.card (E8Action.CarrierEvents.Carrier 1) : ℕ)) 1 = Real.pi / 14 := by
  rw [ParticleAction.Transfer.HalfTurnMixing.quark_channels, channel_element]; norm_num

/-- The lepton share: π over the 10 lepton type-preserving channels at unit length. The lepton
12 route is the jump on the omitted chart (`LeptonRoutes`); no route is asserted here. -/
theorem lepton_share :
    ohmic (Real.pi / ((Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
      E8Constants.CarrierRepresentation.onLepton v = true).card +
        Fintype.card (E8Action.CarrierEvents.Carrier 1) : ℕ)) 1 = Real.pi / 10 := by
  rw [ParticleAction.Transfer.HalfTurnMixing.lepton_channels, channel_element]; norm_num

/-- **The aperture is Barbier's half-turn of directions.** `E8Substrate.Capacity.half_turn_split`
writes an envelope's boundary as an integral over the half-turn `[0, π]` of directions; that
half-turn has measure `π`. -/
theorem half_turn_measure : ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) = Real.pi := by
  simp

/-- A constant-width boundary is that measure times the width (Barbier), so `π` there is a length
per unit width; the refresh sweeps the same half-turn, so the same measure is its aperture. -/
theorem boundary_is_measure_times_width (h : ℝ → ℝ) (hc : Continuous h) (w : ℝ)
    (hw : ∀ θ, h θ + h (θ + Real.pi) = w) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) * w := by
  rw [E8Substrate.Capacity.barbier h hc w hw, half_turn_measure]

theorem aperture_share (N : ℕ) :
    ohmic ((∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) / N) 1 = Real.pi / N := by
  rw [half_turn_measure, channel_element]

/-- **The equal share is Closure.** A share of the half-turn over the `N` channels that no
relabeling of the channels changes (`ParticleSubstrate.HandoffAdmittance.closure_one_price`: a node cannot
price a crossing by what it carries) and that exhausts the half-turn gives each channel `π/N`. -/
theorem equal_share_from_closure (N : ℕ) (hN : 0 < N) (share : Fin N → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin N), ∀ a, share (σ a) = share a)
    (htot : ∑ i, share i = Real.pi) (i : Fin N) : share i = Real.pi / N := by
  have hc : ∀ j, share j = share i := fun j =>
    ParticleSubstrate.HandoffAdmittance.closure_one_price share hsym j i
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  field_simp
  linarith

/-- **The in-cycle transfer is PM-4's boundary conduction**: adjacent, continuous, and it does not
expand capacity. -/
theorem in_cycle_is_boundary_conduction :
    ParticleAction.NodeBoundary.mode 0 = .conduction ∧ (ParticleAction.NodeBoundary.mode 0).continuous = true ∧
      (ParticleAction.NodeBoundary.mode 0).adjacent = true ∧ (ParticleAction.NodeBoundary.mode 0).expandsCapacity = false := by
  decide

/-- **Interface-limited conduction.** The conductance of a transfer limited by an interface is the
interface measure over its thickness (PM-4, Ohm's geometric law). -/
noncomputable def interfaceConductance (measure thickness : ℝ) : ℝ := ohmic measure thickness

/-- **The unit boundary, run along and crossed.** Along it the conductance is `1/π` (the node
paths); across it, at unit thickness, `π` (the in-cycle transfer). -/
theorem across_along_dual :
    ohmic 1 (Real.pi * 1) * interfaceConductance (Real.pi * 1) 1 = 1 := by
  have := Real.pi_pos
  unfold interfaceConductance ohmic
  field_simp

/-- **The in-cycle share.** Channels in parallel add; if together they carry the interface-limited
conductance of the half-turn boundary at unit thickness, and Closure prices them alike, each
carries `π/N`. -/
theorem in_cycle_share (N : ℕ) (hN : 0 < N) (share : Fin N → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin N), ∀ a, share (σ a) = share a)
    (htot : ∑ i, share i = interfaceConductance (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) 1)
    (i : Fin N) : share i = Real.pi / N := by
  refine equal_share_from_closure N hN share hsym ?_ i
  rw [htot, interfaceConductance, half_turn_measure, ohmic, div_one]

end ParticleTransfer.HalfTurnAperture
