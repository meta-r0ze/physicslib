import E8Constants.WeakConfinement
import E8Constants.RequirementComplement
import E8Constants.ReadoutAccounting
import E8Constants.ColourReference

/-!
# The electroweak resource contract and its consequences

`Premises` supplies one electroweak owner for each inventory resource.
The clock owner must cover every displacement of the doublet. Weak
bookings must admit the site-fixed uniform repairs of `WeakReach`.
Clock ownership and confinement follow from these tasks. Each field is a
cited reading (SCOPE, Local resource ownership): one owner per job
(`SectorObligations.economy_single_owner`), clock cover (`weak_is_owner`), and weak reach
(`WeakConfinement.involutive_lift_iff`; shared transport loses to hypercharge by Economy,
`FactorRepair.weak_needs_event`, `repair_least`). The resource inventory is the separate
Inventory row.

* `assignment`: the weak set is `reqSU2` and the hypercharge set is `reqY`.
* `weak_mixing`: `s = 43/N_sys = 1849/8295`.
* `strong_coupling`: `0.11799 < α N_sys/L₃ < 0.11800`, with `L₃ = 12η` from per-channel routing.
* `sterile_included`: the sterile payload is in the hypercharge set. Excluding it (`footprint15`) is
  what `ResourceLedger.sterile_counted` puts more than `3.1σ` from the W mass; that is now a check,
  not the selector.
* `electric_partition`: the two sets are disjoint and their ledgers add to the footprint; with
  stiffness proportional to the ledger, `1/e² = 1/g² + 1/g'²` is the sum over that partition
  (`E8Action.EventCoupling.electric`).
The measured `m_Z` W-mass comparison (`w_mass`) lives in
`tools/e8p/E8PConstants/E8Constants/ReadoutPulls.lean`.
-/

noncomputable section
namespace E8Constants.TableConsequences
open E8Constants GaugeLedgers RequirementComplement

/-- The sole requirement-table contract. Tick motion is separate from
the local weak events used to certify a job. -/
structure Premises where
  f : Res → RequirementRows.Sector
  clock_cover : SectorObligations.Covers
    {if f .clock = .weak then .weak else .hyper}
  weak_jobs : ∀ r, f r = .weak → WeakConfinement.WeakReach r

theorem Premises.clock_weak (P : Premises) : P.f .clock = .weak :=
  WeakConfinement.clock_owner _ P.clock_cover

theorem Premises.weak_confined (P : Premises) (r : Res) (h : P.f r = .weak) :
    r = .clock := (WeakConfinement.weakReach_iff r).mp (P.weak_jobs r h)

/-- Coverage forces weak on the clock, reach excludes all other weak
jobs and the binary owner function assigns the complement. -/
theorem assignment (P : Premises) (r : Res) :
    (P.f r = .weak ↔ r ∈ reqSU2) ∧ (P.f r = .hyper ↔ r ∈ reqY) := by
  refine ⟨⟨fun h => by simp [reqSU2, P.weak_confined r h], fun h => ?_⟩,
    hyper_is_complement P.f P.clock_weak P.weak_confined r⟩
  simp only [reqSU2, Finset.mem_singleton] at h
  subst h; exact P.clock_weak

theorem weak_mixing (_P : Premises) :
    ledger reqSU2 / (ledger reqSU2 + ledger reqY) = 1849 / 8295 := by
  rw [mixing_from_rule]; norm_num [clockRatio, footprint, overhead]

theorem strong_coupling (_P : Premises) :
    (0.11799 : ℝ) < E8Substrate.causalCoupling * (ledger reqSU2 + ledger reqY) / ledger reqColour ∧
      E8Substrate.causalCoupling * (ledger reqSU2 + ledger reqY) / ledger reqColour < 0.11800 := by
  rw [strong_from_rule]; exact ColourReference.strong_from_payload

theorem sterile_included (P : Premises) : P.f (.payload 15) = .hyper := by
  exact ((assignment P _).2).mpr (by simp [reqY])

theorem electric_partition (_P : Premises) {c : ℝ} (hc : 0 < c) :
    Disjoint reqSU2 reqY ∧ ledger (reqSU2 ∪ reqY) = footprint ∧
      E8Action.EventCoupling.gsq (c * ledger reqSU2) * E8Action.EventCoupling.gsq (c * ledger reqY) /
          (E8Action.EventCoupling.gsq (c * ledger reqSU2) + E8Action.EventCoupling.gsq (c * ledger reqY)) =
        E8Action.EventCoupling.gsq (c * footprint) := by
  have hd : Disjoint reqSU2 reqY := by
    rw [Finset.disjoint_left]; intro r hr hr'
    simp only [reqSU2, Finset.mem_singleton] at hr
    subst hr; simp [reqY] at hr'
  refine ⟨hd, ?_, ?_⟩
  · unfold ledger; rw [Finset.sum_union hd]; exact footprint_from_rule
  · rw [← footprint_from_rule]
    exact E8Action.EventCoupling.electric hc (by rw [su2_value]; norm_num)
      (by rw [hyper_value]; norm_num [overhead])

/-- **End to end.** From the premises: the assignment is the table, and the table gives the weak
mixing, the strong coupling and the sterile payload in hypercharge. -/
theorem end_to_end (P : Premises) :
    (∀ r, (P.f r = .weak ↔ r ∈ reqSU2) ∧ (P.f r = .hyper ↔ r ∈ reqY)) ∧
      ledger reqSU2 / (ledger reqSU2 + ledger reqY) = 1849 / 8295 ∧
      ((0.11799 : ℝ) < E8Substrate.causalCoupling * (ledger reqSU2 + ledger reqY) / ledger reqColour ∧
        E8Substrate.causalCoupling * (ledger reqSU2 + ledger reqY) / ledger reqColour < 0.11800) ∧
      P.f (.payload 15) = .hyper :=
  ⟨assignment P, weak_mixing P, strong_coupling P, sterile_included P⟩

/-- The premises are satisfiable. -/
def witness : Premises where
  f := fun r => if r = .clock then .weak else .hyper
  clock_cover := SectorObligations.covers_of_weak (by simp)
  weak_jobs := by
    intro r h
    apply (WeakConfinement.weakReach_iff r).mpr
    by_contra hc
    simp [hc] at h

end E8Constants.TableConsequences
