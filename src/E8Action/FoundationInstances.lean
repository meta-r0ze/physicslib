import E8Action.GeneratorConstraints
import E8Action.AmplitudeTrace
import E8Action.MassGap.SlabGap
import E8Action.MassGap.HessianGap

/-! ## Inhabitability checks
These small instances check the hypotheses themselves. They make no
claim about a selected carrier, an on-shell momentum or a bulk gap. -/
noncomputable section
namespace E8Action

namespace GeneratorConstraints
/-- One site with the trivial unitary action. -/
def singleSite : Data Unit Unit Unit Unit where
  roots := ∅
  position _ := 0
  position_injective := Function.injective_of_subsingleton _
  roots_norm := by simp
  sector _ := .clock
  root_keeps_sector := by simp
  invariantData _ _ := ()
  symmetry := 1
  charge := 0
  siteAction := 1
  sector_invariant := by intros; rfl
  data_invariant := by intros; rfl
  root_neighbourhood_invariant := by simp
  symmetry_positions := by intro _ _ _ _ _ h; exact (h (Subsingleton.elim _ _)).elim
end GeneratorConstraints

namespace AmplitudeTrace
open Matrix SpinorCompleteness VATrace
/-- At the zero operator the four coordinate spinors span the kernel. -/
theorem coordinate_basis : Basis 0 0 (fun i : Fin 4 => Pi.single i (1 : ℂ)) := by
  refine ⟨?_,?_,?_⟩
  · intro s t
    simp [dotProduct,Pi.single_apply,eq_comm]
  · intro s
    have hz : D 0 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D,P,cp,sl]
    rw [hz,zero_mulVec]
  · intro v _
    have he : v = ∑ i, v i • Pi.single i (1:ℂ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
end AmplitudeTrace

namespace MassGap.HessianGap
/-- One edge from each point straight to vacuum, with no congestion. -/
def directPaths (X : Type) [Fintype X] [DecidableEq X] :
    PathSystem (X := X) (E := X) ⟨some,fun _ => none⟩ 1 1 where
  P x := {x}
  tel := by intro g x; simp [scalarDiff,ext]
  len := by simp
  load := by
    intro e
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp at hx hy
    exact hx.symm.trans hy
end MassGap.HessianGap

namespace MassGap.SlabGap
open SimpleGraph ContourRepresentation SlabGeometry
open Classical
/-- A single spatial vertex has no nontrivial closed walks. This
tests the small-parameter regime, not a volume-independent gauge gap. -/
theorem point_regime :
    Regime (⊥ : SimpleGraph Unit) ∅ ((1/16 : ℝ)^2) (Real.sqrt ((1/16 : ℝ)^2)) 0 := by
  apply regime_of_small
  · exact { preconnected := fun x y => by rw [Subsingleton.elim x y] }
  · simp
  · simp
  · intro C _ v p
    cases p with
    | nil => simp [hits]
    | cons h _ => exact False.elim h
  · intro L e
    simpa using SlabDegree.slab_degree_le (⊥ : SimpleGraph Unit) L ∅
      (k := 0) (m := 0) (Δ := 0) (by simp) (by simp) (by simp) e
  · norm_num
  · rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/16)]
    norm_num
end MassGap.SlabGap
end E8Action
