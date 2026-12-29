import AtomSubstrate.NuclearGraph

/-! # Graph assumptions and weighted binding -/
namespace PMAtoms
open AtomSubstrate

/-- Candidate cap. The dimension does not bound the number of neighbours. -/
def degreeCap {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v ≤ 4

theorem tetrahedron_degreeCap : degreeCap tetrahedron := by
  intro v
  rw [tetrahedron_neighbors]
  norm_num

theorem shared_closure_once (c : ℝ) : 2 * c - c = c := by ring

/-- Binding of a complete labelled graph, given link weights and a closure term. -/
def bindingComplete {n : Nat} (w : LinkType → ℝ) (label : Fin n → HadronSubstrate.Nucleon)
    (closure : ℝ) : ℝ :=
  (w .pp) * (completeEdgeCount label .pp : ℝ) +
    (w .pn) * (completeEdgeCount label .pn : ℝ) +
    (w .nn) * (completeEdgeCount label .nn : ℝ) + closure

/-- He-4 binding decomposition: `w_pp + 4 w_pn + w_nn + closure`. -/
theorem he4_binding (w : LinkType → ℝ) (closure : ℝ) :
    bindingComplete w he4Label closure = w .pp + 4 * w .pn + w .nn + closure := by
  unfold bindingComplete
  rw [he4_counts.1, he4_counts.2.1, he4_counts.2.2]
  norm_num
  ring

/-- H-3 binding decomposition. -/
theorem h3_binding (w : LinkType → ℝ) (closure : ℝ) :
    bindingComplete w h3Label closure = 2 * w .pn + w .nn + closure := by
  unfold bindingComplete
  rw [h3_counts.1, h3_counts.2.1, h3_counts.2.2]
  norm_num
  ring

/-- He-3 binding decomposition. -/
theorem he3_binding (w : LinkType → ℝ) (closure : ℝ) :
    bindingComplete w he3Label closure = w .pp + 2 * w .pn + closure := by
  unfold bindingComplete
  rw [he3_counts.1, he3_counts.2.1, he3_counts.2.2]
  norm_num
  ring

end PMAtoms
