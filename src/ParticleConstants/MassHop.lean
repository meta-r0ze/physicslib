import ParticleAction.MassHop
import PersistenceMechanics.BranchPricing
import E8Substrate.PersistenceCounts
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.ReturnCoordination
import PersistenceMechanics.StateIdentity

/-! # Pricing mass hops

ParticleAction.MassHop supplies the packet geometry and return profiles.
This module prices branches, coordinates returns and assigns held tiers.
-/
namespace ParticleConstants.MassHop
open ParticleAction.MassHop
open E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry
open E8Constants.PacketGaugeActions ParticleAction.EPLabelGen

/-- **Least admissible pricing per refresh** (`PersistenceMechanics.BranchPricing`).
With the link firing every tick (`E8Action.MassCurrency.energy_events` sums per-tick
phases) and one long branch per tick: when a closing branch exists (clock generation)
Economy drops each long branch, at most `Delta` counts per refresh; when none exists
(third generation) each is carried for its lifetime `L >= 42`, at least `42 * Delta`. -/
theorem refresh_pricing (L : ℕ) (hL : 42 ≤ L) :
    (∑ _t ∈ Finset.range E8Substrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost true 1 L) = E8Substrate.E8Values.Delta ∧
    42 * E8Substrate.E8Values.Delta ≤ ∑ _t ∈ Finset.range E8Substrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost false 1 L := by
  obtain ⟨h1, h2⟩ := PersistenceMechanics.BranchPricing.refresh_bounds E8Substrate.E8Values.Delta L
  exact ⟨h1, by rw [h2]; exact Nat.mul_le_mul_right _ hL⟩

/-- **Tau's Protocol saving is D.** Coordinating each third-generation packet's carried frame
returns (`PersistenceMechanics.ReturnCoordination`, refresh tick `Delta = 43`): the packets whose
four returns all land on the refresh save all four and leave no event; the others save three
and leave one (the tick-42 return). Economy keeps the first kind (`fewest_events`), so the
Protocol saving is one per frame direction, `D` (`hop_frame`). [Reading of PM-1 Protocol:
returns at one tick are one attempt, and a return at the refresh is the refresh event.] -/
theorem third_return_coordination :
    ((packets 2 (leptonL 1)).map fun p =>
      (PersistenceMechanics.ReturnCoordination.saving ((hopsFrom 2 1 p).map (bestReturn 2 p)) 43,
        (PersistenceMechanics.ReturnCoordination.newEvents
          ((hopsFrom 2 1 p).map (bestReturn 2 p)) 43).card)).Perm
      [(4, 0), (4, 0), (4, 0), (4, 0), (3, 1), (3, 1), (3, 1), (3, 1)] := by
  decide +kernel

/-- **Closed loops for holonomy.** Every clock-generation (mu) packet has a closing branch: its
round trip ends within one tick. No third-generation (tau) branch closes in any packet
(`long_round_trips`); the packets Economy keeps return every branch exactly at the refresh
(`third_return_coordination`). [Reading of PM-1 Toll with `PersistenceMechanics.BranchPricing`:
a branch that does not return the configuration within its phase is not a valid transition,
so it has no closed loop.] Holonomy rule: the 2 pi covering phase is saved only along a closing
branch. mu saves it; tau has none, and its Protocol saving is the D coordinated returns. The
rule must use closing branches, not "returns before the refresh": a tau packet with tick-42
returns would otherwise gain the 2 pi saving and Economy would prefer it (-1 event saved less,
-2 pi more), against `fewest_events`. -/
theorem loop_within_refresh :
    (∀ p ∈ packets 0 (leptonL 1), ((hopsFrom 0 1 p).any fun r => decide (bestReturn 0 p r ≤ 1)) = true) ∧
    ((packets 2 (leptonL 1)).filter fun p =>
      (hopsFrom 2 1 p).all fun r => decide (bestReturn 2 p r = 43)).length = 4 := by
  decide +kernel

theorem third_area :
    (∑ _t ∈ Finset.range E8Substrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost false 1 E8Substrate.E8Values.Delta) =
      E8Substrate.E8Values.Delta ^ 2 := by
  rw [(PersistenceMechanics.BranchPricing.refresh_bounds _ _).2, sq]

/-- [Reading of PM-1 Toll] A carried branch has not returned the configuration, so it is
held in each configuration a valid return may take: the reference and its orientation
reversal, exactly two (`E8Substrate.PersistenceCounts.toll_identity`). With the carried
area `Delta^2` (`third_area`) the leading term is `2 * Delta^2 = chi * Delta^2`. The 2 is
Toll's orientation count, owned by C (it equals chi only because the boundary is a sphere),
not an A-side tier-2 coordinate. -/
theorem third_leading_term :
    ({(0, 0, 0, 0), E8Substrate.PersistenceCounts.flipOrientation (0, 0, 0, 0)} :
      Finset (Fin 32 × Fin 32 × Fin 32 × Fin 5)).card * E8Substrate.E8Values.Delta ^ 2 =
      E8Substrate.E8Values.chi * E8Substrate.E8Values.Delta ^ 2 := by
  rw [E8Substrate.PersistenceCounts.toll_identity.1, E8Substrate.E8Values.chi_eq]

/-- [Reading of PM-1 Toll, as in `third_leading_term`] A colour record has no owned boundary,
so it has no boundary orientation to reverse (`flipOrientation` reverses the boundary
orientation) and holds no reference that reads the interaction direction
(`BoundaryCredits.colour_requires_nothing`; an owned boundary does, `shared_requirements`). A carried branch is then held
in each interaction direction a valid return may take, one orientation: exactly `sigma`. With the
carried area `Delta^2` (`third_area`) the carried term of a tier-2 colour record is
`sigma * Delta^2`, where tau's is `chi * Delta^2`. -/
theorem colour_carried_term :
    ((Finset.univ : Finset (Fin 5)).image fun d =>
        ((0 : Fin 32), (0 : Fin 32), (0 : Fin 32), d)).card * E8Substrate.E8Values.Delta ^ 2 =
      E8Substrate.E8Values.sigma * E8Substrate.E8Values.Delta ^ 2 := by
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.Delta_eq]
  decide

/-- Candidate return configurations of a vertex near the reference `(0,0,0,0)`: the lowest bit
of the third leg (the boundary-orientation bit, `flipOrientation`) and the interaction direction
(`sigma = 5`, numbered as `direction`: `t+` 0, `t-` 1, spatial lines 2-4) free, the other legs
fixed. The reference's direction is `t+`. -/
def returnCandidates : Finset (Fin 32 × Fin 32 × Fin 32 × Fin 5) :=
  (Finset.univ : Finset (Fin 2 × Fin 5)).image fun p =>
    ((0 : Fin 32), (0 : Fin 32), (⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin 32), p.2)

/-- **One rule for the carried hold count.** State identity
(`PersistenceMechanics.StateIdentity.validReturns`): a valid return agrees with the reference on
every reading the record holds; the carried area is held once per valid return.
* tau's owned boundary requires its two references from tier one (`BoundaryCredits.shared_requirements`).
  They sit on the boundary wires, which are the two time orientations
  (`RowTemplate.boundary_wires_are_time`), so tau reads its time orientation: a return must keep
  `t+` (a spatial line reads no orientation, so it differs too). Its hops read no direction
  (`third_links_read_no_direction`) and its boundary orientation is invisible: 2 = chi.
* b holds no reference (`BoundaryCredits.colour_requires_nothing`), no branch closes
  (`third_quark_coordination`) and no hop reads a direction (`third_links_read_no_direction`): it
  holds the leg bit (no boundary, so it is not an orientation) but not the direction: 5 = sigma
  (`colour_carried_term`).
* c has closing branches in half its packets (`charm_return_profile`); each is the forward time
  step (`charm_closing_is_time`), which re-establishes one direction every tick: 1.
[Reading of state identity: what a record holds is what one of its persisting components
re-establishes every refresh (`PersistenceMechanics.StateIdentity`).] -/
theorem held_return_counts :
    (PersistenceMechanics.StateIdentity.validReturns
      (fun c => if c.2.2.2.val < 2 then some c.2.2.2 else none)
      returnCandidates (0, 0, 0, 0)).card = 2 ∧
    (PersistenceMechanics.StateIdentity.validReturns (fun c => c.2.2.1)
      returnCandidates (0, 0, 0, 0)).card = 5 ∧
    (PersistenceMechanics.StateIdentity.validReturns id returnCandidates (0, 0, 0, 0)).card = 1 ∧
    E8Substrate.PersistenceCounts.flipOrientation (0, 0, 0, 0) ∈ returnCandidates := by
  decide

/-- **Every third-generation quark link coordinates like tau's.** For both signs and every
colour, the frame returns land as in `third_return_coordination`: four packets return all four
branches at the refresh (save 4, no event) and four return three at tick 42 (save 3, one event).
So the down and up third-generation records carry the same link subsystem as tau: area
`Delta^2`, Protocol saving `D`. Whatever separates b from tau is on the record side, not in
the link dynamics. -/
theorem third_quark_coordination : ∀ c : Fin 3, ∀ s : Fin 2,
    ((packets 2 (.inl (c, s))).map fun p =>
      (PersistenceMechanics.ReturnCoordination.saving
          ((branchesC 2 (.inl (c, s)) (.inr (.inl (c, s))) p).map
            (bestReturnC 2 (.inl (c, s)) (.inr (.inl (c, s))) p)) 43,
        (PersistenceMechanics.ReturnCoordination.newEvents
          ((branchesC 2 (.inl (c, s)) (.inr (.inl (c, s))) p).map
            (bestReturnC 2 (.inl (c, s)) (.inr (.inl (c, s))) p)) 43).card)).Perm
      [(4, 0), (4, 0), (4, 0), (4, 0), (3, 1), (3, 1), (3, 1), (3, 1)] := by
  decide +kernel

/-- **c's Protocol saving is D - 1.** Coordinating each charm packet's frame returns
(`PersistenceMechanics.ReturnCoordination`, refresh tick 43): packets with a closing branch return
(0, 43, 43, 43), so the three refresh returns merge into the refresh and the closing return stays
one event; packets without one return all four at tick 42, one attempt. Every packet saves 3 and
leaves 1 event, so the saving is `D - 1 = 3`, not tau's `D` (`third_return_coordination`). -/
theorem charm_return_coordination : ∀ c : Fin 3,
    ((packets 0 (.inl (c, 0))).map fun p =>
      (PersistenceMechanics.ReturnCoordination.saving
          ((branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p).map
            (bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p)) 43,
        (PersistenceMechanics.ReturnCoordination.newEvents
          ((branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p).map
            (bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p)) 43).card)).Perm
      [(3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)] := by
  decide +kernel

/-- [Tier rule] A record with a rest packet (no long branch) keeps it: a point (0).
Otherwise it must cover every packet: if every packet has a closing branch, long
branches are dropped: a line (1); if some packet has none, they are carried: an area (2). -/
def tierOf (pat : List ℕ) : ℕ :=
  if pat.contains 0 then 0 else if pat.all (· < 4) then 1 else 2

/-- The least strictly increasing levels above the floors `t` (mass order). A level above the
area is the budget (`SupportDimension.no_support_dimension_three`). Why the levels must be
distinct: `distinct_levels`; why this is the least such assignment: `ladder_least`. -/
def ladder (t : Fin 3 → ℕ) : List ℕ :=
  let a := t 0
  let b := max (t 1) (a+1)
  [a, b, max (t 2) (b+1)]

/-- **Distinct records need distinct levels.** [Reading of Nested Rule 2, Reversible
Encoding, at the mass interface] One family's generations share every charge (coarse
description `q`), and the mass interface reads a record by its held level (metadata). The
generations are distinguishable (different hop keys, `hop_key`), so the combined encoding must
be injective. With the pricing order (a generation whose packets close no branch costs at
least as much at every packet, `ladder_order`, `BranchPricing.least_cost`), the levels rise
strictly. -/
theorem distinct_levels {Q : Type*} (q : Q) (l : Fin 3 → ℕ)
    (h : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode (fun _ : Fin 3 => q) l))
    (hm : l 0 ≤ l 1 ∧ l 1 ≤ l 2) : l 0 < l 1 ∧ l 1 < l 2 := by
  have hi : Function.Injective l := fun x y hxy => h (Prod.ext rfl hxy)
  exact ⟨lt_of_le_of_ne hm.1 fun e => absurd (hi e) (by decide),
    lt_of_le_of_ne hm.2 fun e => absurd (hi e) (by decide)⟩

/-- `ladder t` is admissible: above every floor and strictly increasing. -/
theorem ladder_admissible (t : Fin 3 → ℕ) :
    ∃ a b c, ladder t = [a, b, c] ∧ t 0 ≤ a ∧ t 1 ≤ b ∧ t 2 ≤ c ∧ a < b ∧ b < c :=
  ⟨t 0, max (t 1) (t 0 + 1), max (t 2) (max (t 1) (t 0 + 1) + 1), rfl,
    le_rfl, by omega, by omega, by omega, by omega⟩

/-- **Economy picks the ladder.** Every admissible assignment lies above `ladder t` at each
generation, so the ladder is the least-cost one. -/
theorem ladder_least (t l : Fin 3 → ℕ) (ht : ∀ i, t i ≤ l i) (h01 : l 0 < l 1) (h12 : l 1 < l 2) :
    List.Forall₂ (· ≤ ·) (ladder t) [l 0, l 1, l 2] := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  simp only [ladder, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨h0, ?_, ?_⟩ <;> omega

/-- **The declared tier sets follow.** In mass order (placed indices 1, 0, 2) the rule
gives charged leptons and down quarks 0, 1, 2 and up quarks 0, 2, 3. -/
theorem declared_tier_sets :
    ladder ![tierOf [0, 0, 0, 0, 0, 0, 0, 0], tierOf [1, 1, 1, 1, 3, 3, 3, 3],
      tierOf [4, 4, 4, 4, 4, 4, 4, 4]] = [0, 1, 2] ∧
    ladder ![tierOf [0, 2, 2, 2, 2, 2, 2, 4], tierOf [3, 3, 3, 3, 4, 4, 4, 4],
      tierOf [4, 4, 4, 4, 4, 4, 4, 4]] = [0, 2, 3] := by
  decide

end ParticleConstants.MassHop
