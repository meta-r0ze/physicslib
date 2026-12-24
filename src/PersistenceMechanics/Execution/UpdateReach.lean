import PersistenceMechanics.Requirements
import Mathlib.Data.List.Rotate
import Mathlib.Topology.Instances.Int

/-!
# What the requirements do not say: reach and order

* `any_reach`: the three requirements give no bound on how far one update moves a state. For each distance there is an update that obeys all three and moves each state by it. So a limit of one hop is a property of the substrate.
* `one_order_commutes`: two relabellings that keep the cyclic order of one list commute on it. So one ordered round cannot have a symmetry group whose elements do not commute.

No substrate is assumed.
-/

namespace PersistenceMechanics.Execution.UpdateReach

/-- **Any reach obeys the requirements.** -/
theorem any_reach (d : ℕ) : ∃ r : Requirements.PMRequirements ℤ, ∀ x, dist (r.step x) x = d :=
  ⟨{ step := fun x => x + d
     cost := fun x => |(x : ℝ)|
     finiteness := fun c => (Metric.finite_isBounded_inter_isClosed (s := (Set.univ : Set ℤ)) (K := Metric.closedBall 0 c) DiscreteTopology.isDiscrete Metric.isBounded_closedBall isClosed_univ).subset
        fun x hx => ⟨by rw [Metric.mem_closedBall, Int.dist_eq]; simpa using hx, trivial⟩
     conservation := add_left_injective _
     causality := fun y => ⟨y - d, by ring⟩ }, fun x => by simp⟩

/-- **Symmetries of one cyclic order commute.** -/
theorem one_order_commutes {α : Type*} (l : List α) (f g : α → α) (hf : ∃ m, l.map f = l.rotate m) (hg : ∃ n, l.map g = l.rotate n) {a : α} (ha : a ∈ l) : f (g a) = g (f a) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  have e : (l.map g).map f = (l.map f).map g := by
    rw [hn, hm, List.map_rotate, List.map_rotate, hn, hm, List.rotate_rotate, List.rotate_rotate, add_comm]
  rw [List.map_map, List.map_map] at e
  exact List.map_inj_left.1 e a ha

end PersistenceMechanics.Execution.UpdateReach
