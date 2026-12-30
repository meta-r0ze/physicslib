import PersistenceMechanics.LedgerSigns
import PersistenceMechanics.Requirements
import E8Substrate.OccupancyCost
import E8Substrate.E8Values
import E8Constants.ProgramClasses
import ParticleAction.ClockWalk
import ParticleAction.FootprintNoGo
import E8Substrate.PersistenceCounts
import ParticleSubstrate.ClockSymmetry

/-!
# Ring capacity and spatial extension

Registration bounds on the 43-site receiver ring, for any request field
(`registrations_le_horizon`), and the spatial geometry of root executions: the
aligned chart has no root along a fixed spatial clock line (`no_fixed_spatial_root`),
every execution step changes space (`execution_changes_space`), and the roots
reachable in `t` ticks are counted (`rootReachableFinset`, `box_counts`).
ReversalEvents supplies the registration/reversal bridge. The particle mass
reading is rest phase per tick of the amplitude walk (E8Action).
-/

noncomputable section
namespace ParticleAction.SpacetimeProgram
open ParticleAction.IsolatedExcitation
open ParticleAction.RingRates
open ParticleAction.RingSurvivors
open ParticleAction.HeavyFlipControl

open ParticleSubstrate
open E8Action.ClockAlignment
open E8Substrate.E8Values

/-- A port step preserves the number of occupied Boolean ports. -/
theorem portStep_population {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (P : RingReceiver.PortField n) :
    portBitCountN n (RingReceiver.portStep either r P) = portBitCountN n P := by
  calc
    _ = portBitCountN n (RingReceiver.arrivals P) := by
      unfold portBitCountN
      apply Finset.sum_congr rfl
      intro x _
      rw [portStep_apply]
      exact portBitCount_applyGuard _ _
    _ = _ := portBitCountN_arrivals n P

/-- One localized bit can register at most once per tick. -/
theorem tickCount_le_population {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (P : RingReceiver.PortField n) :
    tickCount either r P ≤ portBitCountN n P := by
  rw [← portBitCountN_arrivals n P]
  apply Finset.sum_le_sum
  intro x _
  generalize RingReceiver.arrivals P x = q
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> simp [portBitCountPorts] <;> split <;> omega

/-- This holds for every request field and every horizon, without Capacity. -/
theorem registrations_le_horizon {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (x0 : Fin n) (T : ℕ) :
    localizedSumN n either r x0 T ≤ T := by
  have hp : ∀ t : ℕ, portBitCountN n
      ((RingReceiver.portStep either r)^[t] (localizedPortsN n x0 activePacket)) = 1 := by
    intro t
    induction t with
    | zero => simpa [active_activePacket] using localizedPortsN_occupancy n x0 activePacket
    | succ t ih => rw [Function.iterate_succ_apply', portStep_population, ih]
  calc
    _ ≤ ∑ _t ∈ Finset.range T, 1 := by
      apply Finset.sum_le_sum
      intro t _
      rw [sum_flag_eq_tick]
      exact (tickCount_le_population either r _).trans_eq (hp t)
    _ = T := by simp

/-- No spacetime root lies on a fixed spatial line in the aligned chart. -/
theorem no_fixed_spatial_root : ∀ r ∈ E8Action.ClockAlignment.spacetimeRoots,
    ¬ (ClockSymmetry.chart r 1 = 0 ∧ ClockSymmetry.chart r 2 = 0 ∧
       ClockSymmetry.chart r 3 = 0) := by decide +kernel

/-- One primitive spacetime root per tick, with no extra firing rule. -/
structure RootExecution where
  position : ℕ → E8Action.ClockRing.V
  event : ℕ → {r : E8Action.ClockRing.V // r ∈ E8Action.ClockAlignment.spacetimeRoots}
  next : ∀ t, position (t+1) = position t + (event t).val

/-- Such an execution exists: the same root at each tick. -/
theorem rootExecution_exists : Nonempty RootExecution := by
  obtain ⟨r, h⟩ := List.exists_mem_of_length_pos
    (show 0 < E8Action.ClockAlignment.spacetimeRoots.length by rw [E8Action.ClockAlignment.spacetimeRoots_length]; norm_num)
  exact ⟨⟨fun t => t • r, fun _ => ⟨r, h⟩, fun t => succ_nsmul r t⟩⟩

/-- Already one tick cannot remain on a fixed spatial clock line. -/
theorem execution_changes_space (p : RootExecution) (t : ℕ) :
    ¬ (ClockSymmetry.chart (p.position (t+1)) 1 = ClockSymmetry.chart (p.position t) 1 ∧
       ClockSymmetry.chart (p.position (t+1)) 2 = ClockSymmetry.chart (p.position t) 2 ∧
       ClockSymmetry.chart (p.position (t+1)) 3 = ClockSymmetry.chart (p.position t) 3) := by
  intro h
  have ha (z w : E8Action.ClockRing.V) : ClockSymmetry.chart (z+w) =
      ClockSymmetry.chart z + ClockSymmetry.chart w := Matrix.mulVec_add _ _ _
  rw [p.next t, ha] at h
  apply no_fixed_spatial_root (p.event t).val (p.event t).property
  exact ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩

/-- The full allowed displacement words retain the exact upstream step set. -/
def rootReachable (ticks : ℕ) : Set E8Action.ClockRing.V :=
  {z | ∃ w : List E8Action.ClockRing.V, w.length = ticks ∧
    (∀ r ∈ w, r ∈ E8Action.ClockAlignment.spacetimeRoots) ∧ w.sum = z}

/-- A finite enumeration of that set, suitable for small certified horizons. -/
def rootReachableFinset : ℕ → Finset E8Action.ClockRing.V
  | 0 => {0}
  | t + 1 => (E8Action.ClockAlignment.spacetimeRoots.toFinset ×ˢ rootReachableFinset t).image
      (fun q => q.1 + q.2)

/-- The enumerator is exactly the upstream word-reachability definition. -/
theorem mem_rootReachableFinset (t : ℕ) (z : E8Action.ClockRing.V) :
    z ∈ rootReachableFinset t ↔ z ∈ rootReachable t := by
  induction t generalizing z with
  | zero => simp [rootReachableFinset, rootReachable]
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨⟨r,d⟩, hrd, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hr, hd⟩ := Finset.mem_product.mp hrd
      obtain ⟨w, hw, hmem, rfl⟩ := (ih d).mp hd
      exact ⟨r :: w, by simp [hw], by simpa using And.intro (List.mem_toFinset.mp hr) hmem, by simp⟩
    · rintro ⟨w, hw, hm, rfl⟩
      cases w with
      | nil => simp at hw
      | cons r w =>
        apply Finset.mem_image.mpr
        refine ⟨(r, w.sum), Finset.mem_product.mpr ⟨?_, ?_⟩, by simp⟩
        · exact List.mem_toFinset.mpr (hm r (by simp))
        · apply (ih w.sum).mpr
          exact ⟨w, by simpa using hw, fun r hr => hm r (by simp [hr]), rfl⟩

/-- Restrict to the first supplied number of spatial chart axes.
This restricts every step, not only its endpoint. -/
def directionRoots (directions : ℕ) : List E8Action.ClockRing.V :=
  E8Action.ClockAlignment.spacetimeRoots.filter fun r =>
    ∀ i : Fin 3, directions ≤ i.val → ClockSymmetry.chart r ⟨i.val+1, by omega⟩ = 0

theorem direction_root_counts :
    (directionRoots 0).length = 0 ∧ (directionRoots 1).length = 4 ∧
    (directionRoots 2).length = 12 ∧ (directionRoots 3).length = 24 := by decide +kernel

/-- The first event has exactly the existing 24 possible endpoints. -/
theorem root_first_card : (rootReachableFinset 1).card = 24 := by decide +kernel

/-- The cube envelope uses the same one-dimensional slices as causal_cone_card.
This is an envelope count, not a root-path footprint. -/
def boxConeCount (directions period : ℕ) : ℕ :=
  ∑ t ∈ Finset.range period, (2*t+1)^directions

theorem box_one (period : ℕ) : boxConeCount 1 period = period^2 := by
  unfold boxConeCount
  simp only [pow_one]
  rw [← E8Substrate.PersistenceCounts.causal_cone_card period]
  apply Finset.sum_congr rfl
  intro t _
  exact (E8Substrate.PersistenceCounts.slice_card t).symm

theorem box_counts :
    boxConeCount 0 Delta = 43 ∧ boxConeCount 1 Delta = 1849 ∧
    boxConeCount 2 Delta = 105995 ∧ boxConeCount 3 Delta = 6835753 := by decide +kernel

end ParticleAction.SpacetimeProgram
