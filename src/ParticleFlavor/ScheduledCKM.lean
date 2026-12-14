import ParticleAction.NodeCarrier
import ParticleFlavor.CKM

/-! Constraints on the service implementation of the CKM comparison. -/
noncomputable section
namespace ParticleFlavor.CKM
open Matrix

/-- The two outer factors alone exclude every common fixed class in a single
frame. This says nothing about the price of changing frames. -/
theorem no_common_class {c s d t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (r : Fin 3)
    (a : ParticleAction.NodeLaws.OneClassNode (rot12 c s) r)
    (b : ParticleAction.NodeLaws.OneClassNode (rot23 d t) r) : False := by
  have x := a.2
  have y := b.2
  rw [Matrix.mulVec_single_one] at x y
  fin_cases r
  · simpa [rot12, hs] using congrFun x 1
  · simpa [rot12, hs] using congrFun x 0
  · simpa [rot23, ht] using congrFun y 1

open ParticleAction.NodeCarrier ParticleAction.DensityGrain in
/-- Conditional transport from actual scheduled net operators to every
pointer weight. The hypothesis names the order and does not select it. -/
theorem scheduled_born (p : Program) (n : ℕ) (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ)
    (h : word p n = [rot12 c12 s12, rot13 c13 s13 u, rot23 c23 s23]) (i j : Fin 3) :
    ((columnRays ((tick p)^[n] (0,1)).2 j) i i).re =
      Complex.normSq (ckm c12 s12 c23 s23 c13 s13 u i j) := by
  rw [ParticleAction.NodeCarrier.run, h, born_from_columns]
  have eq : passageRecord [rot12 c12 s12, rot13 c13 s13 u, rot23 c23 s23] =
      Matrix.of (ckm c12 s12 c23 s23 c13 s13 u) := by
    rw [ckm_eq_product]
    simp [passageRecord, Matrix.mul_assoc]
  simp only [eq, Matrix.of_apply]

end ParticleFlavor.CKM
