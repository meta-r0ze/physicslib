import PMFlavor.HalfTurnMixing
import PMFlavor.KronSeries
import PMSubstrate.CapacityBarbier
import PMKAutomaton.Interface

/-!
# `π` as a length and as an aperture: one Ohmic law for every mixing element

The node-crossing paths use `π` as an impedance (a unit boundary, `VubSeriesPath`, `KronSeries`;
the envelopes `env w = πw + χ` of the removed unbased envelope candidate; the node's capacity term `πΔ` in `Z_geo`). The
in-cycle mixing needs `π/N` as an admittance (`HalfTurnMixing`). Both follow from Ohm's geometric
law, conductance = aperture / length (`ohmic`), once it is said which way the transfer crosses the
half-turn.

* **Along a boundary: `π` is a length.** Barbier gives a width-`w` envelope a boundary of length
  `πw` (`PMSubstrate.Capacity.barbier`: the half-turn of directions times the width). A transfer
  that runs along it, through a unit aperture, has conductance `1/(πw)` (`boundary_element`); this is
  the boundary of `|V_ub|` and the envelopes of `Z_geo` and `|V_cb|`.
* **Through the refresh: `π` is an aperture.** The weak refresh is the sign exchange, a half-turn
  (`CarrierActions.same_axis_iff`); the transfer it carries passes through that half-turn of
  directions rather than along a boundary. Shared equally (Closure,
  `HandoffAdmittance.closure_one_price`) over the `N` type-preserving channels in parallel, each gets
  aperture `π/N` at unit length, conductance `π/N` (`channel_element`), and together they carry the
  whole half-turn (`channels_total`).

With the rule derived for the node (`KronSeries`: a quark coupling is the admittance between the
two generations; a lepton-axis mixing probability is a conductance, Landauer), the in-cycle mixings
are `s₁₂ = π/14` (quark amplitude, direct coupling, no node to eliminate) and
`sin²θ₁₂ = π/10` (lepton probability) (`in_cycle_quark`, `in_cycle_lepton`).

This is the generator reading of `HalfTurnMixing`, so its solar value is `π/10 = 0.3142` rather than
the supplied `1/(2φ) = sin(π/10) = 0.3090`; which rule holds is open (PMFlavor TODO), and JUNO's full
precision separates them (`E8PConstants.CandidateTests`).

The `π` in both roles is one quantity, the measure of Barbier's half-turn of directions
(`half_turn_measure`): a boundary is that measure times a width (`boundary_is_measure_times_width`),
and the refresh, a half-turn, sweeps the same measure as its aperture (`aperture_share`).

Premises, listed separately (status: candidate):
1. cross-orbit label-blindness: `equal_share_from_closure` assumes invariance under **every**
   permutation of the channels; the physical type-preserving symmetries keep vector and spinor
   channels in separate orbits, so the equal share across orbits is Closure's label-blind pricing,
   not a symmetry;
2. conductance normalization: the channels together carry the whole half-turn measure `π` as
   conductance (Barbier gives the measure, not that the transport exhausts it);
3. the aperture reading: the transfer crosses the refresh through its half-turn of directions,
   rather than along it.
-/

namespace PMFlavor.HalfTurnAperture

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

theorem in_cycle_quark :
    ohmic (Real.pi / ((Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
      PMConstants.CarrierRepresentation.onLepton v = false).card +
        Fintype.card (PMAction.CarrierEvents.Carrier 1) : ℕ)) 1 = Real.pi / 14 := by
  rw [HalfTurnMixing.quark_channels, channel_element]; norm_num

theorem in_cycle_lepton :
    ohmic (Real.pi / ((Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
      PMConstants.CarrierRepresentation.onLepton v = true).card +
        Fintype.card (PMAction.CarrierEvents.Carrier 1) : ℕ)) 1 = Real.pi / 10 := by
  rw [HalfTurnMixing.lepton_channels, channel_element]; norm_num

/-- **The aperture is Barbier's half-turn of directions.** `PMSubstrate.Capacity.half_turn_split`
writes an envelope's boundary as an integral over the half-turn `[0, π]` of directions; that
half-turn has measure `π`. -/
theorem half_turn_measure : ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) = Real.pi := by
  simp

/-- A constant-width boundary is that measure times the width (Barbier), so `π` there is a length
per unit width; the refresh sweeps the same half-turn, so the same measure is its aperture. -/
theorem boundary_is_measure_times_width (h : ℝ → ℝ) (hc : Continuous h) (w : ℝ)
    (hw : ∀ θ, h θ + h (θ + Real.pi) = w) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) * w := by
  rw [PMSubstrate.Capacity.barbier h hc w hw, half_turn_measure]

theorem aperture_share (N : ℕ) :
    ohmic ((∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) / N) 1 = Real.pi / N := by
  rw [half_turn_measure, channel_element]

/-- **The equal share is Closure.** A share of the half-turn over the `N` channels that no
relabeling of the channels changes (`PMConstants.HandoffAdmittance.closure_one_price`: a node cannot
price a crossing by what it carries) and that exhausts the half-turn gives each channel `π/N`. -/
theorem equal_share_from_closure (N : ℕ) (hN : 0 < N) (share : Fin N → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin N), ∀ a, share (σ a) = share a)
    (htot : ∑ i, share i = Real.pi) (i : Fin N) : share i = Real.pi / N := by
  have hc : ∀ j, share j = share i := fun j =>
    PMConstants.HandoffAdmittance.closure_one_price share hsym j i
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  field_simp
  linarith

end PMFlavor.HalfTurnAperture
