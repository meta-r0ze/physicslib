import PMKAutomaton.RestSchedule
import PMSubstrate.ScheduleReconstruction
import PMAction.GenerationEncoding

/-!
# The substrate refresh before reference and particle execution

Within the existing channel-serialization, gap-only reconstruction and
clock-discriminant premises, the refresh has 43 slots, 32 channel services
and 11 idle slots, with no adjacent idle. The active pattern and service
order are not unique. This is the forced numerical base in that model,
not a derivation of its observation model from an unspecified dynamics.

Each of the two D4 sectors has two distinct eight-carrier classes. The
omitted class and the input/output order are free. Service uses finite
addresses for those carriers; the omitted-class coding is exactly
GenerationEncoding. No D4-sector label is identified with a KA outer wall.
Class permutations below are symmetries of this counting/label model,
not asserted clock-preserving symmetries of the interacting walk.

The KA symmetric tick still has 48 root factors before its coin. Their
physical durations, resource ownership and parallel realization are absent.
Neither a multi-slot serial tick nor a one-slot parallel tick is selected.
The conditional rate conversion states its clock input explicitly. A
positive timing annotation alone is not an admitted factor execution.
-/
noncomputable section
namespace PMKAutomaton.SubstrateSchedule
open Matrix PMSubstrate PMSubstrate.E8Values PMAction

/-- D4 sector, input/output address, and one of eight minimal-carrier addresses.
These are channel service labels, not a physical primitive instruction list. -/
abbrev Service := Fin 2 × Fin 2 × Fin Channels.channelCapacity

/-- The omitted nonzero glue class in each D4 sector; the pair is not selected. -/
abbrev Choice := Fin 2 → Fin 3

def serviceClass (o : Choice) (x : Service) : Fin 3 :=
 (finSuccAboveEquiv (o x.1) x.2.1).val

def classServices (o : Choice) (sector : Fin 2) (c : Fin 3) : Finset Service :=
 Finset.univ.filter fun x => x.1=sector ∧ serviceClass o x=c

theorem service_card : Fintype.card Service=Channels.channelTotal := by
 rw [Channels.channel_total]
 norm_num [Service,Channels.channel_capacity.1]

/-- These addresses have the already proved carrier cardinality; this
supplies a coding bijection, not a preferred physical carrier ordering. -/
theorem carrier_addresses (c : Fin 3) :
 Nonempty (Fin Channels.channelCapacity ≃ CarrierEvents.Carrier c) := by
 exact ⟨Fintype.equivOfCardEq (by simpa [Channels.channel_capacity.1] using (CarrierEvents.carrier_card c).symm)⟩

theorem direction_card : ∀ (sector direction : Fin 2),
 (Finset.univ.filter fun x : Service => x.1=sector ∧ x.2.1=direction).card=8 := by
 decide +kernel

/-- Every selected class receives eight channel services; the omitted one
receives none. Which class is omitted is still the parameter o. -/
theorem class_card : ∀ (o : Choice) (sector : Fin 2) (c : Fin 3),
 (classServices o sector c).card=if c=o sector then 0 else 8 := by
 decide +kernel

theorem pair_relabel (p : Equiv.Perm (Fin 3)) (g : Fin 3) :
 GenerationEncoding.occupiedClasses (p g)=
   (GenerationEncoding.occupiedClasses g).image p := by
 ext c
 simp only [GenerationEncoding.occupiedClasses,Finset.mem_erase,Finset.mem_univ,
   and_true,Finset.mem_image]
 constructor
 · intro hc
   refine ⟨p.symm c,?_,p.apply_symm_apply c⟩
   intro he
   apply hc
   calc
    c=p (p.symm c) := (p.apply_symm_apply c).symm
    _=p g := congrArg p he
 · rintro ⟨x,hx,rfl⟩
   exact fun he => hx (p.injective he)

/-- Independent omitted-class choices in two sectors. Direction names can
also be exchanged; their numerical service counts are unchanged. -/
theorem choice_count : Fintype.card Choice=9 ∧
 Fintype.card {s : Finset (Fin 3) // s.card=2}=3 := by
 constructor
 · norm_num [Choice,Fintype.card_fun]
 · exact GenerationEncoding.pair_types_three

/-- A labelled realization of the fixed refresh; no specific pattern is chosen. -/
structure Refresh where
 active : Finset (Fin Delta)
 label : Service ≃ {s : Fin Delta // s∈active}
 gap : NoAdjacentIdle (finRotate Delta) active

theorem refresh_counts (R : Refresh) : R.active.card=32 ∧
 (Finset.univ \ R.active).card=11 ∧ NoAdjacentIdle (finRotate Delta) R.active := by
 have hc := Fintype.card_congr R.label
 have ha : R.active.card=32 := by simpa [Service,Channels.channel_capacity.1] using hc.symm
 refine ⟨ha,?_,R.gap⟩
 have hi := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R.active)
 simp only [Finset.card_univ,Fintype.card_fin,Delta_eq,ha] at hi
 omega

theorem refresh_exists : Nonempty Refresh := by
 obtain ⟨active,ha,hg⟩ := baseline_schedule_exists
 refine ⟨⟨active,Fintype.equivOfCardEq ?_,hg⟩⟩
 simp [Service,Delta_eq,ha,Channels.channel_capacity.1]

/-- Numerical forcing under exactly the existing schedule/candidate premises. -/
theorem forced_refresh {D : ℕ}
 (h : ScheduleReconstruction.Reconstructible Channels.channelTotal D)
 (hc : D∈discriminantCandidates) : D=43 ∧
 ∃ active : Finset (Fin D),active.card=32 ∧
 (Finset.univ \ active).card=11 ∧ NoAdjacentIdle (finRotate D) active := by
 rw [Channels.channel_total] at h
 have hd := ScheduleReconstruction.schedule_selects_43_of_reconstructible h hc
 subst D
 obtain ⟨_,active,_,ha,hg⟩ := ScheduleReconstruction.slot_schedule_of_reconstructible h
 refine ⟨rfl,active,ha,?_,hg⟩
 have hi := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ active)
 simp only [Finset.card_univ,Fintype.card_fin,ha] at hi
 omega

def classSlots (R : Refresh) (o : Choice) (sector : Fin 2) (c : Fin 3) : Finset (Fin Delta) :=
 (classServices o sector c).image fun x => (R.label x).val

theorem class_slots (R : Refresh) (o : Choice) (sector : Fin 2) (c : Fin 3) :
 (classSlots R o sector c).card=if c=o sector then 0 else 8 := by
 have hi : Function.Injective (fun x : Service => (R.label x).val) :=
   fun _ _ h => R.label.injective (Subtype.ext h)
 exact (Finset.card_image_of_injective _ hi).trans (class_card o sector c)

/-- One headline bundle: the selected period, channel services, idle count,
no-idle adjacency, and every unselected class-pair quota. -/
theorem execution_base {D : ℕ}
 (h : ScheduleReconstruction.Reconstructible Channels.channelTotal D)
 (hc : D∈discriminantCandidates) : D=43 ∧
 ∃ R : Refresh,R.active.card=32 ∧ (Finset.univ \ R.active).card=11 ∧
 NoAdjacentIdle (finRotate Delta) R.active ∧
 ∀ (o : Choice) (sector : Fin 2) (c : Fin 3),
 (classSlots R o sector c).card=if c=o sector then 0 else 8 := by
 obtain ⟨R⟩ := refresh_exists
 obtain ⟨ha,hi,hg⟩ := refresh_counts R
 exact ⟨(forced_refresh h hc).1,R,ha,hi,hg,class_slots R⟩

/-- Timing metadata is an open input, not an execution of the 48-factor word. -/
structure Timing where
 slotsPerTick : ℝ
 positive : 0<slotsPerTick

theorem timing_free (tau : ℝ) (ht : 0<tau) :
 ∃ timing : Timing,timing.slotsPerTick=tau := ⟨⟨tau,ht⟩,rfl⟩

/-- p is expected work per KA tick, under an explicit constant-flux reading.
The supplied tau converts KA ticks to substrate slots. No event law is selected. -/
theorem rate_conversion (timing : Timing) (p : ℝ) :
 PersistenceMechanics.OperationalClock.tickCount (p/timing.slotsPerTick) Delta=
 (Delta:ℝ)*p/timing.slotsPerTick := by
 unfold PersistenceMechanics.OperationalClock.tickCount
 ring

/-- If each factor is a distinct serial slot, a tick needs at least 48
slots before the coin. This does not assume such primitive admission. -/
theorem serial_duration (N : ℕ)
 (slot : Fin (AlignedRootWalk.order++AlignedRootWalk.order.reverse).length → Fin N)
 (h : Function.Injective slot) : 48≤N := by
 have hb := serialization_bound slot h
 simpa only [RestSchedule.root_factor_inventory] using hb

/-- Under that serial model, nonnegative per-tick work has this refresh upper
bound. A parallel implementation and its timing need a separate execution proof. -/
theorem serial_rate_bound (N : ℕ) (hN : 48≤N) (p : ℝ) (hp : 0≤p) :
 (Delta:ℝ)*p/(N:ℝ)≤(Delta:ℝ)*p/48 := by
 have hn : (48:ℝ)≤N := by exact_mod_cast hN
 exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num [Delta_eq]) hp) (by norm_num) hn

end PMKAutomaton.SubstrateSchedule
