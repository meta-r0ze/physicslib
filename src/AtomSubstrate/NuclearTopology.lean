import AtomSubstrate.NuclearGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Counts on simple graphs
Two distinct neighbours at every vertex is an explicit hypothesis. -/
noncomputable section
namespace AtomSubstrate

/-- **Closed-system lower bound.** Minimum degree 2 forces at least `A` edges. -/
theorem closed_min_edges {A : Nat} (G : SimpleGraph (Fin A)) [DecidableRel G.Adj]
    (h : ∀ v, 2 ≤ G.degree v) : A ≤ G.edgeFinset.card := by
  have hsum : (∑ v, G.degree v) = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hle : A * 2 ≤ ∑ v, G.degree v := by
    calc
      A * 2 = ∑ _v : Fin A, 2 := by simp
      _ ≤ ∑ v, G.degree v := by
        exact Finset.sum_le_sum (fun v _ => h v)
  omega

/-- **Open (line) systems.** A tree is the minimal connected graph: `A − 1` edges. -/
theorem tree_edges {A : Nat} (G : SimpleGraph (Fin A)) [DecidableRel G.Adj]
    (hG : G.IsTree) : G.edgeFinset.card = A - 1 := by
  have h := hG.card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- The triangle `K3` has degree 2 at every vertex. -/
theorem triangle_degree (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
  fin_cases v <;> decide

/-- The triangle has exactly three edges. -/
theorem triangle_edges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  decide

/-- Every nonempty simple graph of minimum degree two has at least
three vertices. The triangle attains both the vertex and edge bounds. -/
theorem triangle_is_minimal_closed {A : ℕ} (G : SimpleGraph (Fin A))
    [DecidableRel G.Adj] (pos : 0 < A) (h : ∀ v, 2 ≤ G.degree v) :
    3 ≤ A ∧ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≤ G.edgeFinset.card := by
  have b := lt_of_le_of_lt (h ⟨0,pos⟩) (G.degree_lt_card_verts _)
  rw [Fintype.card_fin] at b
  rw [triangle_edges]
  exact ⟨b,le_trans b (closed_min_edges G h)⟩

/-- First Betti number (independent cycles) for a connected finite simple graph. -/
def cycleRank {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Nat :=
  G.edgeFinset.card + 1 - Fintype.card V

/-- The triangle has one independent cycle. -/
theorem triangle_cycleRank : cycleRank (⊤ : SimpleGraph (Fin 3)) = 1 := by
  unfold cycleRank
  rw [triangle_edges]
  norm_num

/-- The tetrahedron has three independent cycles. -/
theorem tetrahedron_edges_top : tetrahedron.edgeFinset.card = 6 := by
  decide

theorem tetrahedron_cycleRank : cycleRank tetrahedron = 3 := by
  unfold cycleRank
  rw [tetrahedron_edges_top]
  norm_num

/-- An open tree has no independent cycle. -/
theorem tree_cycleRank {A : Nat} (G : SimpleGraph (Fin A)) [DecidableRel G.Adj]
    (hG : G.IsTree) (hA : 0 < A) : cycleRank G = 0 := by
  unfold cycleRank
  rw [tree_edges G hG]
  simp
  omega

end AtomSubstrate
