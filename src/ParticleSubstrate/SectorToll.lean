import ParticleSubstrate.SpinRootFamily
import PersistenceMechanics.PillarNecessity
import ParticleSubstrate.NodeCarriers
import E8Action.CommonResponse
import E8Substrate.NetCost

/-!
# Sector Toll: registered tick duration and transition-event prices

A RegisteredTransition has strictly ordered integer tick endpoints. Its
duration is therefore at least one tick, and such a transition schedule
satisfies the generic positive duration-floor / no-Zeno mechanism. This scope
is explicit: a root word's internal factors or multiple simultaneous changes
are not thereby distinct one-tick transitions. Which primitives are registered is
`PersistenceMechanics.TickRegistration`: inside one tick, steps of one type landing on one state
are one event (Protocol), steps returning to the refresh are none, and a different type (a
conjugate change) is its own event.

The other Toll reading is a transition's persistence probability, as in
PersistenceEvents.toll_persistence. With unit primitive toll a marginal event
probability contributes that probability to expected price (CommonResponse).
These probabilities are not Hamiltonian carrier coefficients or the duration
floor. No phase conversion or LightSpectrum parameter is changed here.

NodeCarriers supplies reference-wall class incidence and calibrated node
current, not a complete priced execution. A leg calibrated to the node's
admittance has through probability alpha and expected unit-toll price alpha.
For two leg services the sum is 2 alpha; a unique two-amplitude passage has
squared magnitude alpha^2, while the floating equal-leg network has admittance
alpha/2. Neither quantity is substituted for the per-leg price. ParticleTransfer's data
select the series reading for a two-leg path: `readout_quark_13` reads the
series admittance `1/(2Z + π)` (two legs and a boundary) as the amplitude.
Port conditions, mandatory trials and same-wall event admission remain inputs.
The calibrated alpha is a THROUGH event; the complementary stream weight is
1-alpha. Class-incidence routing alone does not identify an exchange with
either measured event.
Direct class routes have zero such node legs but no derived total bypass price.
The opposite-wall restoring process is not fixed by reference stationarity.
-/
noncomputable section
namespace ParticleSubstrate.SectorToll
open E8Action E8Substrate PersistenceMechanics

/-- A registered tick transition advances the discrete clock. Internal factors
of a tick are not automatically registered transitions of this type. -/
structure RegisteredTransition where
 start : ℕ
 finish : ℕ
 forward : start < finish

def RegisteredTransition.duration (e : RegisteredTransition) : ℝ :=
 ((e.finish-e.start : ℕ):ℝ)

/-- The integer-indexed walk's own n -> n+1 update is exactly one tick.
This does not serialize its internal factors into additional clock ticks. -/
def walkTick (n : ℕ) : RegisteredTransition := ⟨n,n+1,Nat.lt_succ_self n⟩

theorem walk_tick_duration (n : ℕ) : (walkTick n).duration=1 := by
 simp [walkTick, RegisteredTransition.duration]

theorem duration_floor (e : RegisteredTransition) : 1 ≤ e.duration := by
 have hn : 1 ≤ e.finish-e.start := by have := e.forward; omega
 unfold RegisteredTransition.duration
 exact_mod_cast hn

theorem discrete_toll {E : Type*} [NormedAddCommGroup E]
    {P : Type*} (m : PillarNecessity.Model E P) (h : m.tollFloor=1) : PillarNecessity.Toll m := by
 unfold PillarNecessity.Toll
 rw [h]
 norm_num

/-- Registered transitions have unbounded elapsed duration along any infinite
schedule. The registration requirement is not an extra duration assumption. -/
theorem registered_not_zeno (schedule : ℕ → RegisteredTransition) (T : ℝ) :
    ∃ N, ∀ n ≥ N, T < ∑ k ∈ Finset.range n, (schedule k).duration :=
 Pillars.toll_excludes_zeno (by norm_num : (0:ℝ)<1)
   (fun k => duration_floor (schedule k)) T

/-- Under the existing calibrated node-current contract, the one-leg
through event contributes alpha at unit primitive toll. -/
theorem calibrated_leg_price (w : ℝ)
    (h : ∀ nL nR, ParticleSubstrate.HandoffAdmittance.leftOutflow w nL nR-nL =
      causalCoupling*(nR-nL)) :
    w=causalCoupling ∧ CommonResponse.responseCost 1 1 w=causalCoupling := by
 have hw := NodeCarriers.calibrated_weight h
 exact ⟨hw, by simp [CommonResponse.responseCost, hw]⟩

/-- Expected price for an admitted count of equally calibrated leg services.
Linearity of marginal event counts needs no independence. -/
theorem leg_service_price (legs : ℕ) (toll : ℝ) :
    CommonResponse.responseCost toll legs causalCoupling = toll*(legs:ℝ)*causalCoupling := rfl

/-- Amplitude and event-probability readings of one calibrated leg. -/
theorem one_leg_readings (t : ℝ) (ht : t^2=causalCoupling) :
    |t|=Real.sqrt causalCoupling ∧
      CommonResponse.responseCost 1 1 (t^2)=causalCoupling :=
 ⟨E8Transfer.NodeElimination.one_leg t _ ht, by simp [CommonResponse.responseCost, ht]⟩

/-- Two fixed leg amplitudes, two counted leg services, and floating-node
admittance are different contracts. This does not select a physical path. -/
theorem two_leg_readings (s t : ℝ) (hs : s^2=causalCoupling) (ht : t^2=causalCoupling) :
    |s*t|=causalCoupling ∧ (s*t)^2=causalCoupling^2 ∧
    CommonResponse.responseCost 1 2 causalCoupling=2*causalCoupling ∧
    1/(1/causalCoupling+1/causalCoupling)=causalCoupling/2 := by
 refine ⟨E8Transfer.NodeElimination.two_legs s t _ causalCoupling_bounds.1.le hs ht, ?_, ?_,
   NodeCarriers.two_leg_admittance⟩
 · rw [mul_pow, hs, ht, pow_two]
 · simp [CommonResponse.responseCost]

/-- Reference-wall incidence only; it does not count primitive passages. -/
theorem reference_routing (r a : E8Substrate.Glue) (hr : r≠0) (ha : a≠0) :
    E8Transfer.ReferenceRouting.Direct r a ↔ a=r := NodeCarriers.reference_class_direct r a hr ha

/-- No-read bypass metadata is not calibrated by a node-current law. Even
label-invariance admits any constant probability; this is an accounting
annotation, not admission of a physical bypass schedule. -/
theorem bypass_probability_not_selected (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ p : Fin 3 → ℝ, (∀ i, p i=q) ∧
      (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ sigma : Equiv.Perm (Fin 3), ∀ i, p (sigma i)=p i) :=
 ⟨fun _ => q, fun _ => rfl, fun _ => hq, fun _ _ => rfl⟩

/-- Unit-toll pricing of the substrate transition persistence probability;
its existing filter product remains PersistenceEvents.toll_persistence. -/
theorem substrate_persistence_price :
    CommonResponse.responseCost 1 1 (tollTerm baseline)=tollTerm baseline := by
 simp [CommonResponse.responseCost]

open AlignedRootWalk

/-- Testing the node-leg interpretation requires a calibrated current
for each direction. With that extra condition the sum prices 24
through trials, distinct from a single vertex keeping trial. -/
theorem calibrated_roots (w : Root → ℝ)
    (h : ∀ r nL nR, HandoffAdmittance.leftOutflow (w r) nL nR - nL =
      causalCoupling * (nR-nL)) :
    (order.map w).sum = 24 * causalCoupling := by
  have he : w = fun _ => causalCoupling := funext fun r =>
    (SectorToll.calibrated_leg_price _ (h r)).1
  rw [he]
  exact (SpinRootFamily.rate_sum (fun _ => causalCoupling)).trans (by ring)

end ParticleSubstrate.SectorToll
