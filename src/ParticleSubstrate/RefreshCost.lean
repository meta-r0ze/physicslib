import ParticleSubstrate.SubstrateSchedule
import ParticleSubstrate.LineCount
import ParticleSubstrate.SpinRootFamily
import PersistenceMechanics.TickRegistration
import PersistenceMechanics.EventCount
import PersistenceMechanics.Requirements
import E8Substrate.ClosureSymmetry

/-!
# Transition counts for the ordered refresh

Use a uniform observation time for slot fractions. Multiplying by
the period returns counts per refresh. These are gross registrations,
not phase radians or six independent additions to the vacuum index.
-/
noncomputable section
namespace ParticleSubstrate.RefreshCost
open Finset AlignedRootWalk SubstrateSchedule PersistenceMechanics
open E8Substrate E8Substrate.E8Values EventCount

/-- With one registration per occurrence the ordered Toll has
unit-cost expectation 25 per refresh under any slot assignment.
The event family samples a single time, without independence. -/
theorem ordered_toll (slot : Fin (order.length + 1) ↪ Fin Delta) :
    expectedCost 1 (fun i => {slot i}) = 25 / 43 ∧
    (Delta : ℝ) * expectedCost 1 (fun i => {slot i}) = 25 := by
  rw [expected_count_linear]
  norm_num [prob,order_complete.1,Delta_eq]

/-- The uniform label measure gives the same work fraction for
every booking. The reference bill here is the additional read
cost, not the cost of maintaining the cell. -/
theorem service_shares {o : Choice} (C : VectorChart o)
    (work : Finset Service) (hw : work.card = 25) (hs : work ⊆ remaining C.axisBooking)
    (p : Service → ℝ) (inv : ∀ σ : Equiv.Perm Service, ∀ x, p (σ x) = p x)
    (norm : ∑ x, p x = 1) :
    (∑ x ∈ work, p x) = 25/32 ∧
    (∑ x ∈ C.axisBooking, p x) = 4/32 ∧
    (∑ x ∈ remaining C.axisBooking \ work, p x) = 3/32 ∧
    (∑ _x ∈ C.axisBooking, E8Constants.ReferenceEconomy.readCost true) = 0 := by
  have hu (x) : p x = 1/32 := by
    rw [ClosureSymmetry.invariant_measure_uniform p inv norm x,service_card,
      Channels.channel_total]
    norm_num
  refine ⟨?_,?_,?_,C.reserved_bill⟩ <;>
    norm_num [hu,hw,C.axis_card,D_eq,card_sdiff_of_subset hs,C.residual]

/-- The weaker clock symmetry alone gives three orbit prices.
Both the ordered root total and the coin charge are independent
of the traffic convention. Uniform pricing is a special case. -/
theorem orbit_bill (w : Root → ℝ) (coin : ℝ)
    (inv : ∀ g r, w (rootAction g r) = w r) :
    (order.map w).sum + coin =
      6*w (seed 0) + 6*w (seed 1) + 12*w (seed 2) + coin := by
  have he : w = (fun r => w (seed (rootKind r))) := by
    funext r
    obtain ⟨g,hg⟩ := orbit_hit r
    exact (congrArg w hg.symm).trans (inv g _)
  conv_lhs => rw [he]
  exact congrArg (· + coin) (SpinRootFamily.rate_sum (fun i => w (seed i)))

/-- Protocol relative to a baseline of one attempted registration
per ordered occurrence. Remove duplicate attempts first and then
distinct returns. A return can never earn both credits. -/
theorem protocol_balance {τ σ : Type} [DecidableEq τ] [DecidableEq σ]
    (base : σ) (word : List (TickRegistration.Step τ σ))
    (h : word.length = order.length + 1) :
    (TickRegistration.registered base word).card +
      (word.length - word.toFinset.card) +
      (word.toFinset.filter fun x => x.2 = base).card = 25 := by
  have hf := card_filter_add_card_filter_not (s := word.toFinset) (fun x => x.2 = base)
  have hl := List.toFinset_card_le word
  unfold TickRegistration.registered
  rw [order_complete.1] at h
  omega

/-- Capacity on any subset of the line's ticks, in the phase unit
of LineCount. Equality uses the constant eigenvalue −1 on the mask.
In particular 25 occupied slots allow 25π, while the entire clock
allows 43π. The mask itself is an input. -/
theorem masked_capacity (S : Finset (Fin Delta)) :
    IsGreatest {p : ℝ | ∃ z : Fin Delta → ℂ, (∀ i, z i * star (z i) = 1) ∧
      p = ∑ i ∈ S, E8Action.AlignedRestPhase.eigenphase (z i)}
      (S.card * Real.pi) := by
  constructor
  · refine ⟨fun _ => -1,by simp,?_⟩
    simp [E8Action.AlignedRestPhase.eigenphase]
  · rintro p ⟨z,_,rfl⟩
    have hb (i : Fin Delta) (_ : i ∈ S) :
        E8Action.AlignedRestPhase.eigenphase (z i) ≤ Real.pi :=
      Real.arccos_le_pi _
    simpa using sum_le_sum hb


/-- A Governor credit needs actual suppressed offers. For a proposed
offer set inside the non-axis budget, retaining all ordered work
bounds the credit by three unit offers. The bound is not a booking.
The comparison is conditional on offering at most one per address. -/
theorem governor_bound {o : Choice} (C : VectorChart o)
    (work offers kept : Finset Service) (hw : work.card = 25)
    (live : work ⊆ kept) (hk : kept ⊆ offers) (ho : offers ⊆ remaining C.axisBooking) :
    (offers \ kept).card ≤ 3 ∧
    prob kept = prob offers - prob (offers \ kept) ∧
    ((offers \ kept).card = 3 ↔ offers = remaining C.axisBooking ∧ kept = work) := by
  have h1 := card_le_card live
  have h2 := card_le_card ho
  have h3 := C.residual
  have hsub : offers \ kept ⊆ offers := sdiff_subset
  have he : offers \ (offers \ kept) = kept := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
      fun h => ⟨hk h,fun hu => hu.2 h⟩⟩
  refine ⟨?_,by simpa only [he] using removal_subtracts _ _ hsub,?_⟩
  · rw [card_sdiff_of_subset hk]; omega
  · rw [card_sdiff_of_subset hk]
    constructor
    · intro h
      exact ⟨eq_of_subset_of_card_le ho (by omega),
        (eq_of_subset_of_card_le live (by omega)).symm⟩
    · rintro ⟨rfl,rfl⟩
      omega

/-- The signs are PM's. Only use this identity after putting the
six expectations in common units and excluding duplicate credits. -/
theorem signed_refresh (bill : Requirements.Pillar → ℝ) (ht : bill .toll = 25) :
    (∑ p : Requirements.Pillar, (p.sign : ℝ) * bill p) =
      bill .capacity + bill .map + 25 + bill .margin -
        (bill .protocol + bill .governor) := by
  have h : (univ : Finset Requirements.Pillar) =
      {.capacity,.map,.protocol,.governor,.toll,.margin} := rfl
  rw [h]
  simp [Requirements.Pillar.sign,Requirements.Pillar.regulates,ht]
  <;> ring

end ParticleSubstrate.RefreshCost
