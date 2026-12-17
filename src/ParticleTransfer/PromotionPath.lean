import ParticleConstants.LightPair
import ParticleTransfer.TransferGraph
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
(`LinkKronComparison.two_leg_from_incidence`). The coupled side follows from NodeBoundary.startsInside_iff_couples.
One-cell feasibility with the same signed endpoint jobs remains the input to selected_return.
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

open E8Constants.CarrierRepresentation

/-- Promotion starts on the coupled wall. Its one crossing counts
changes of side, not changes of service class. Every raw class-2 key
misses the vector booking, including on the coupled wall. On the chart
omitting 2 there are no such services in the first place. -/
theorem promotion_keys {o : Choice} (C : VectorChart o) :
    ParticleAction.NodeBoundary.path 2 = [true, true, false] ∧
    ParticleAction.NodeBoundary.legs 2 = 1 ∧
    ∀ j ∈ C.axisBooking, serviceClass o j = 0 := by
  refine ⟨by decide, ParticleAction.NodeBoundary.legs_values.2.1, ?_⟩
  intro j hj
  obtain ⟨⟨s,v⟩,_,rfl⟩ := Finset.mem_image.mp hj
  exact C.vectorClass s (C.code s v)

/-- At D jobs the test for credit is exactly both signed comparisons
on both banks. The key includes the carrier and the refresh address.
An off-axis vector or a different slot fails this test. -/
theorem signed_credit_iff {o : Choice} (C : VectorChart o)
    (jobs : Booking) (hn : jobs.card = D) :
    geometricIndex - Real.pi * ((jobs ∩ C.axisBooking).card : ℝ) =
      geometricIndex - Real.pi * (D : ℝ) ↔
    ∀ b : Bool, ∃ v : V, onLepton v = true ∧ positive v = b ∧
      ∀ s, C.key (s,v) ∈ jobs := by
  rw [refresh_credit_iff C jobs hn]
  constructor
  · rintro rfl
    exact C.least_hop_support.1
  · intro h
    exact (Finset.eq_of_subset_of_card_le (C.least_hop_support.2 h)
      (by rw [C.axis_card, hn])).symm

/-- The only feasibility witness needed for joint selection is a
one-cell implementation doing the two signed comparisons in place.
It need not be the selected implementation. Selection compares
recurring action with that witness at the same task. -/
theorem selected_return {o : Choice} (C : VectorChart o)
    (fits : ℕ → Booking → Prop) (cost : ℕ → ℕ → ℝ)
    (hw : ∀ k, StrictMono (fun m => cost m k)) (hp : StrictMono (cost 1))
    (n : ℕ) (jobs : Booking) (hn : 0 < n) (hj : jobs.card = D)
    (witness : ∃ B : Booking, fits 1 B ∧ B.card = D ∧
      ∀ b : Bool, ∃ v : V, onLepton v = true ∧ positive v = b ∧ ∀ s, C.key (s,v) ∈ B)
    (least : ∀ m B, fits m B → cost n (jobs \ C.axisBooking).card ≤
      cost m (B \ C.axisBooking).card) :
    n = 1 ∧ jobs = C.axisBooking ∧
      envelope n / (geometricIndex - Real.pi * ((jobs ∩ C.axisBooking).card : ℝ)) =
        CKM.vcb := by
  obtain ⟨B, hB, hc, hs⟩ := witness
  have hpaid := (signed_credit_iff C B hc).mpr hs
  have eq := (refresh_credit_iff C B hc).mp hpaid
  have hm := least 1 B hB
  rw [eq, Finset.sdiff_self, Finset.card_empty] at hm
  obtain ⟨width, sub⟩ := least_envelope jobs C.axisBooking n hn cost hw hp hm
  have credit := (full_credit_iff jobs C.axisBooking hj).mpr sub
  refine ⟨width, (refresh_credit_iff C jobs hj).mp credit, ?_⟩
  rw [width, Nat.cast_one, credit, vcb_eq]

open ParticleConstants ParticleSubstrate.WallRestPhase ParticleSubstrate.RestWorkload

/-- The double cover advances refresh parity while retaining the decoded
sign. Even the projection to a *fixed* wall preserves that sign. -/
theorem cover_sign (e : Bool ≃ BoundaryInterface.Stream) (p : Ports)
    (odd : Bool) (v : Bool → V) (s : Fin 2) {o : Choice} (C : VectorChart o) :
    C.key (s, v (e.symm (Bool.xor (!odd) (((step (arcMarkers 43))^[43] p).2)))) =
      C.key (s, v (e.symm (Bool.xor odd p.2))) := by
  rw [LightPair.tracked_direction]

/-- Project the two traversals of each tracked orientation to services.
The sign representatives exist by the first clause of least_hop_support.
A sheet is a refresh parity in wall_double_cover. Its destination bank
is an argument because light_wall_type types banks, not times. -/
def coverJobs {o : Choice} (C : VectorChart o) (v : Bool → V)
    (wall : Bool → Bool → Fin 2) : Booking :=
  Finset.univ.image fun x : Bool × Bool => C.key (wall x.1 x.2, v x.1)

/-- Exact missing-key test. Repeating a bank on one sign loses just
the opposite bank for that sign, regardless of the other stream. -/
theorem missing_cover_key {o : Choice} (C : VectorChart o) (v : Bool → V)
    (hv : ∀ b, onLepton (v b) = true ∧ positive (v b) = b)
    (wall : Bool → Bool → Fin 2) (b : Bool) (s : Fin 2) :
    C.key (s,v b) ∈ C.axisBooking \ coverJobs C v wall ↔
      wall b false ≠ s ∧ wall b true ≠ s := by
  rw [Finset.mem_sdiff, C.booked, (hv b).1, and_iff_right rfl]
  constructor
  · intro h
    have miss (t : Bool) : wall b t ≠ s := by
      intro he
      apply h
      exact Finset.mem_image.mpr ⟨(b,t), Finset.mem_univ _, by simp [he]⟩
    exact ⟨miss false, miss true⟩
  · rintro ⟨hf,ht⟩ h
    obtain ⟨⟨a,t⟩,_,he⟩ := Finset.mem_image.mp h
    have eq : (wall a t, v a) = (s,v b) := C.inj he
    have hab : a = b := (hv a).2.symm.trans
      ((congrArg positive (congrArg Prod.snd eq)).trans (hv b).2)
    subst a
    cases t
    · exact hf (congrArg Prod.fst eq)
    · exact ht (congrArg Prod.fst eq)

/-- The projected services exhaust the booking iff each sign changes
banks. Either starting bank works, independently for each sign.
Rule 1 credits two shared reference data independently of chart
(BoundaryCredits.shared_credit and credit_independent_of_chart).
Neither its attachment nor its credit contains this bank transition. -/
theorem cover_booking_iff {o : Choice} (C : VectorChart o) (v : Bool → V)
    (hv : ∀ b, onLepton (v b) = true ∧ positive (v b) = b)
    (wall : Bool → Bool → Fin 2) :
    coverJobs C v wall = C.axisBooking ↔ ∀ b, wall b false ≠ wall b true := by
  constructor
  · intro he b hab
    have miss := missing_cover_key C v hv wall b (1 - wall b false)
    rw [he, Finset.sdiff_self] at miss
    have hn : wall b false ≠ 1 - wall b false := by
      generalize wall b false = i
      fin_cases i <;> decide
    exact Finset.notMem_empty _ (miss.mpr ⟨hn, hab ▸ hn⟩)
  · intro h
    apply Finset.Subset.antisymm
    · intro j hj
      obtain ⟨⟨b,t⟩,_,rfl⟩ := Finset.mem_image.mp hj
      exact (C.booked _ _).mpr (hv b).1
    · apply C.least_hop_support.2
      intro b
      refine ⟨v b,(hv b).1,(hv b).2,fun s => ?_⟩
      by_contra hn
      obtain ⟨hf,ht⟩ := (missing_cover_key C v hv wall b s).mp
        (Finset.mem_sdiff.mpr ⟨(C.booked _ _).mpr (hv b).1,hn⟩)
      have hd := h b
      omega

/-- If raw stream direction addresses the wall bijectively, reversal
does supply the bank change. The chart can be named either way.
Read with one runner, the second index is a later refresh. For the
reference doublet it is the stream within one refresh: each sign is a
runner and runs both streams per refresh (BoundaryInterface), so the
four keys fall in one refresh (OVERVIEW, "One refresh, two runners"). -/
theorem direction_booking {o : Choice} (C : VectorChart o) (v : Bool → V)
    (hv : ∀ b, onLepton (v b) = true ∧ positive (v b) = b)
    (e : Bool ≃ BoundaryInterface.Stream) (bank : BoundaryInterface.Stream ≃ Fin 2) :
    coverJobs C v (fun b odd => bank (Bool.xor odd (e b))) = C.axisBooking := by
  apply (cover_booking_iff C v hv _).mpr
  intro b h
  have he := bank.injective h
  change Bool.xor false (e b) = Bool.xor true (e b) at he
  cases hdir : e b <;> rw [hdir] at he <;> contradiction

end ParticleTransfer.PromotionPath
