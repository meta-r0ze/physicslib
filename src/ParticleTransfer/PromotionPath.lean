import ParticleSubstrate.SubstrateSchedule
import ParticleTransfer.CKM
import E8Substrate.E8Values

/-!
# `|V_cb|` as the promotion path: a one-cell envelope through a leg whose covering is saved

`TransferGraph`: two generation transfers cross the reference node. The jump (class on the other
wall) is `|V_ub|`, the admittance of two legs and a boundary (`VubSeriesPath`); the promotion
(class on the reference's wall) is `|V_cb| = (π + χ)/(Z − Dπ)` (`CKM.vcb`), so far supplied. No
series or parallel path of whole legs gives it, and no rule in `TransferAmplitude` does
(`E8PConstants.CandidateTests.vcb_not_two_leg`, `promo_rules_excluded`).

**Both numbers are envelopes.** Barbier's envelope of width `w` is `πw + χ` (`envelope`;
`HalfTurnAperture`: a boundary of length `πw`, plus the map's `χ`). The node's impedance is its
envelope at the clock period plus the four small pillar terms (`node_envelope`:
`Z = env(Δ) + (protocol + governor + toll + margin)`).

* The denominator is one leg with the covering saved. `πD = 2πχ` is the sphere's covering, which
  the owner of a closing path saves (ParticleConstants `LightPair`, `CorrectionsII.SplitPricing`; the nucleon base
  `Δ² − πD`). Removing it from one leg leaves the envelope at period `Δ − D`
  (`covering_saved`): `Z − Dπ = env(Δ − D) + small terms`. So the earlier pillar form
  `Z_p(1)/Z_p(T − D)` and `(π + χ)/(Z − Dπ)` are the same path; they differ only by the small terms
  (`0.04%`).
* The numerator is a one-cell envelope, `env(1) = π + χ` (`vcb_eq`).

**Reading (candidate, 2026-12-10).** By Ohm's law of `HalfTurnAperture` (conductance = aperture /
length), the promotion moves a one-cell envelope (aperture `env(1)`) along one node leg whose
closing path the reference owns (length `Z − πD`, covering saved). PM-4's transfer types fit: a
capacity promotion moves capacity, an envelope; a coordinate jump moves a point, unit aperture, and
its other-wall path has no owner on the far side, so no saving and a boundary to cross (`|V_ub|`).
The one leg is the node-boundary crossing count (`ParticleAction.NodeBoundary.legs`: the reference-
wall change has one leg); the jump's two legs are the class vertex's degree
(`LinkKronComparison.two_leg_from_incidence`). Open: the ParticleSubstrate reading that the node's interior is the
reference's wall side, and why the aperture is one cell wide.
-/

noncomputable section
namespace ParticleTransfer.PromotionPath
open E8Substrate E8Substrate.E8Values

/-- **Barbier's envelope of width `w`**: a boundary `πw` plus the map's `χ`. -/
def envelope (w : ℝ) : ℝ := Real.pi * w + (chi : ℝ)

/-- The four small pillar terms of a cell. -/
def smallTerms : ℝ :=
  protocolTerm baseline + governorTerm baseline + tollTerm baseline + marginTerm baseline

/-- **The node's impedance is its envelope at the clock period** plus the small terms. -/
theorem node_envelope :
    geometricIndex = envelope (E8Substrate.E8Values.Delta : ℝ) + smallTerms := by
  unfold geometricIndex impedance capacityTerm mapTerm envelope smallTerms chi
  ring

/-- **One leg with the covering `πD` saved is the envelope at period `Δ − D`.** -/
theorem covering_saved :
    geometricIndex - Real.pi * (D : ℝ) =
      envelope ((E8Substrate.E8Values.Delta : ℝ) - (D : ℝ)) + smallTerms := by
  rw [node_envelope]
  unfold envelope
  ring

/-- **`|V_cb|` is a one-cell envelope over a leg with the covering saved.** -/
theorem vcb_eq : CKM.vcb = envelope 1 / (geometricIndex - Real.pi * (D : ℝ)) := by
  unfold CKM.vcb envelope
  simp only [chi_eq, D_eq, Nat.cast_ofNat, mul_one]
  all_goals ring_nf


/-- Count only services that the reference already performs on this
very path. Full credit at fixed width requires inclusion, not just
equal numbers of services. -/
theorem full_credit_iff {ι : Type*} [DecidableEq ι] (path paid : Finset ι)
    (hn : path.card = D) :
    geometricIndex - Real.pi * ((path ∩ paid).card : ℝ) =
      geometricIndex - Real.pi * (D : ℝ) ↔ path ⊆ paid := by
  rw [sub_right_inj, mul_right_inj' Real.pi_pos.ne', Nat.cast_inj, ← hn]
  constructor
  · intro h
    have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : path ∩ paid ⊆ path)
      h.ge
    exact he ▸ (Finset.inter_subset_right : path ∩ paid ⊆ paid)
  · intro h
    rw [Finset.inter_eq_left.mpr h]

/-- Unit aperture and full saving can be selected together only under
a joint feasibility premise. A monotone cost in both the cell count
and uncovered service count suffices, without an exchange rate. -/
theorem least_envelope {ι : Type*} [DecidableEq ι] (path paid : Finset ι)
    (n : ℕ) (hn : 0 < n) (cost : ℕ → ℕ → ℝ)
    (hw : ∀ k, StrictMono (fun m => cost m k)) (hp : StrictMono (cost 1))
    (h : cost n (path \ paid).card ≤ cost 1 0) :
    n = 1 ∧ path ⊆ paid := by
  have he : 1 ≤ n := hn
  have hm : cost 1 (path \ paid).card ≤ cost n (path \ paid).card :=
    (hw _).monotone he
  have hz := hp.le_iff_le.mp (hm.trans h)
  have hzero := Nat.eq_zero_of_le_zero hz
  rw [hzero] at h
  exact ⟨le_antisymm ((hw 0).le_iff_le.mp h) he,
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)⟩

open ParticleSubstrate.SubstrateSchedule

/-- With D distinct path keys the full saving is equivalent to exact
reuse of the refresh booking. A key means the same work in the same
slot. The equivalence cannot certify physical reuse from equal sizes. -/
theorem refresh_credit_iff {o : Choice} (C : VectorChart o)
    (path : Booking) (hn : path.card = D) :
    geometricIndex - Real.pi * ((path ∩ C.axisBooking).card : ℝ) =
      geometricIndex - Real.pi * (D : ℝ) ↔ path = C.axisBooking := by
  rw [full_credit_iff path C.axisBooking hn]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le h (by rw [C.axis_card, hn]),
    fun h => h.le⟩

end ParticleTransfer.PromotionPath
