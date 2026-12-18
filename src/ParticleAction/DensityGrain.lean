import PersistenceMechanics.Execution.InducedWhole
import E8Action.CommonResponse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Canonical density and ordered column-projector readings. Covariance holds for every
linear update; unitarity additionally preserves the trace/norm. No generator is selected. -/
noncomputable section
namespace ParticleAction.DensityGrain
open Matrix PersistenceMechanics.ReversibleEncoding
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def density (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec v (star v)
def conjugateStep (U : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) := U * ρ * Uᴴ

omit [DecidableEq ι] in
theorem density_update (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    density (U *ᵥ v) = conjugateStep U (density v) := by
  simp [density, conjugateStep, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [DecidableEq ι] in
theorem density_lumpable (U : Matrix ι ι ℂ) : Lumpable (fun v => U *ᵥ v) density := by
  intro v w h
  change density (U *ᵥ v) = density (U *ᵥ w)
  rw [density_update, density_update, h]

omit [DecidableEq ι] in
theorem density_iterate (U : Matrix ι ι ℂ) (v : ι → ℂ) (t : ℕ) :
    (conjugateStep U)^[t] (density v) = density ((fun w => U *ᵥ w)^[t] v) :=
  readout_iterate _ density _ (fun w => (density_update U w).symm) t v

omit [DecidableEq ι] in
theorem density_trace (v : ι → ℂ) : (density v).trace.re = E8Action.CommonResponse.nsq v := by
  change (∑ i, v i * star (v i)).re = _
  simp [E8Action.CommonResponse.nsq, dotProduct, mul_comm]

theorem trace_preserved (U : Matrix ι ι ℂ) (hu : U ∈ unitary _) (ρ : Matrix ι ι ℂ) :
    (conjugateStep U ρ).trace = ρ.trace := by
  have hunit : Uᴴ * U = 1 := hu.1
  unfold conjugateStep
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

def columnRays (V : Matrix ι ι ℂ) (j : ι) : Matrix ι ι ℂ := density (V.col j)

omit [DecidableEq ι] in
theorem column_update (U V : Matrix ι ι ℂ) (j : ι) :
    columnRays (U*V) j = conjugateStep U (columnRays V j) := by
  have h : (U*V).col j = U *ᵥ V.col j := rfl
  unfold columnRays
  rw [h, density_update]

omit [DecidableEq ι] in
theorem column_lumpable (U : Matrix ι ι ℂ) :
    Lumpable (fun V => U*V) columnRays := by
  intro V W h
  funext j
  change columnRays (U*V) j = columnRays (U*W) j
  rw [column_update, column_update, congrFun h j]

omit [Fintype ι] [DecidableEq ι] in
theorem born_from_columns (V : Matrix ι ι ℂ) (i j : ι) :
    ((columnRays V j) i i).re = Complex.normSq (V i j) := by
  change ((V i j) * star (V i j)).re = _
  simp [Complex.mul_conj]

/-- Products act rightmost first. The cumulative column record descends under each
left passage but need not reconstruct the word (commuting/cancelling words can coincide). -/
def passageRecord (word : List (Matrix ι ι ℂ)) : Matrix ι ι ℂ :=
  word.foldl (fun V U => U*V) 1

theorem append_passage (word : List (Matrix ι ι ℂ)) (U : Matrix ι ι ℂ) :
    passageRecord (word ++ [U]) = U * passageRecord word := by simp [passageRecord, List.foldl_append]
end ParticleAction.DensityGrain
