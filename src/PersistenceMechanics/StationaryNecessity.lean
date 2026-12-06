import PersistenceMechanics.Pillars
import Mathlib.Analysis.Normed.Group.Real

/-!
# A stationary record: Capacity and Toll

`PillarNecessity.Model` is for a drifting record (positive drift forces Map; unequal drives force
Protocol). A stationary record, such as the vacuum's reference background (a zero mode: PMAction
`Execution.ModeRecord.stationary_fixed`), has no drift and nothing to keep coherent. What it still
owes: its reserve stays nonnegative while it pays its upkeep, and its elapsed time is unbounded for
every admitted tick schedule.

* `two_necessary`: a persisting stationary record has Capacity (`demand <= intake`) and Toll
  (a positive tick floor).
* `persists_iff`: with a positive tick floor and a nonnegative start, it persists exactly when
  `demand <= intake`: Capacity is also sufficient.

Substrate-independent.
-/

noncomputable section
namespace PersistenceMechanics.StationaryNecessity

/-- A stationary record: a reserve with constant intake and demand, and a tick floor. -/
structure Model where
  reserve : ℕ → ℝ
  intake : ℝ
  demand : ℝ
  reserve_step : ∀ t, reserve (t + 1) = reserve t - demand + intake
  tollFloor : ℝ
  toll_nonneg : 0 ≤ tollFloor

def AllowedDurations (m : Model) (dt : ℕ → ℝ) : Prop := ∀ t, 0 < dt t ∧ m.tollFloor ≤ dt t

/-- The reserve stays nonnegative, and elapsed time is unbounded for every admitted schedule. -/
def Persists (m : Model) : Prop :=
  (∀ t, 0 ≤ m.reserve t) ∧
    ∀ dt, AllowedDurations m dt → ∀ T : ℝ, ∃ n : ℕ, T < ∑ k ∈ Finset.range n, dt k

def Capacity (m : Model) : Prop := m.demand ≤ m.intake
def Toll (m : Model) : Prop := 0 < m.tollFloor

theorem capacity_necessary (m : Model) (hp : Persists m) : Capacity m := by
  by_contra h
  have hd : 0 < m.demand - m.intake := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨t, _, ht⟩ := Pillars.starvation (r := m.reserve) hd
    (fun t => by rw [m.reserve_step]; ring_nf; exact le_rfl)
  exact (not_lt_of_ge (hp.1 t)) ht

theorem toll_necessary (m : Model) (hp : Persists m) : Toll m := by
  by_contra h
  have hz : m.tollFloor = 0 := le_antisymm (le_of_not_gt h) m.toll_nonneg
  obtain ⟨dt, hd, hzeno⟩ := Pillars.zeno_without_toll
  have ha : AllowedDurations m dt := fun t => ⟨hd t, by rw [hz]; exact (hd t).le⟩
  obtain ⟨n, hn⟩ := hp.2 dt ha 1
  exact (not_lt_of_ge (hzeno n).le) hn

/-- **A persisting stationary record has Capacity and Toll.** -/
theorem two_necessary (m : Model) (hp : Persists m) : Capacity m ∧ Toll m :=
  ⟨capacity_necessary m hp, toll_necessary m hp⟩

/-- **With a tick floor and a nonnegative start, Capacity is also sufficient.** -/
theorem persists_iff (m : Model) (h0 : 0 ≤ m.reserve 0) (hT : 0 < m.tollFloor) :
    Persists m ↔ Capacity m := by
  refine ⟨capacity_necessary m, fun hc => ⟨?_, ?_⟩⟩
  · intro t
    induction t with
    | zero => exact h0
    | succ k ih =>
      rw [m.reserve_step]
      unfold Capacity at hc
      linarith
  · intro dt hd T
    obtain ⟨N, hN⟩ := Pillars.toll_excludes_zeno (c := m.tollFloor) hT (fun k => (hd k).2) T
    exact ⟨N, hN N le_rfl⟩

end PersistenceMechanics.StationaryNecessity
