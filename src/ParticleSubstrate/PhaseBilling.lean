import PersistenceMechanics.OperationalBilling
import E8Substrate.E8Values
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Unwrapped phase billing of an occupied line -/
noncomputable section
namespace ParticleSubstrate.PhaseBilling
open PersistenceMechanics.OperationalBilling E8Substrate.E8Values

/-- The one record owns its visits. The price convention here is
unwrapped phase, distinct from the state flag used for a comparison. -/
def visits (θ : ℝ) (hθ : 0 < θ) : Cycle (Fin Delta) Unit Delta where
  slot := id
  owner := fun _ => ()
  price := fun _ => θ
  price_nonneg := fun _ => hθ.le

theorem one_visit (θ : ℝ) (hθ : 0 < θ) (t : Fin Delta) :
    (visits θ hθ).workAt t = θ := by
  unfold Cycle.workAt
  rw [Finset.sum_eq_single t]
  · simp [visits]
  · intro i _ hi
    simp [visits, hi]
  · simp

/-- A raw reserve grows by π − θ, whereas debt with one paid
phase per tick must stay constant. Even the first step fails at the unit. -/
theorem raw_reserve_fails (R : ℕ → ℝ) (θ : ℝ) (hθ : 0 < θ) (hl : θ < Real.pi)
    (hr : ∀ t : ℕ, R t = (t : ℝ) * (Real.pi - θ)) :
    R 1 ≠ R 0 + θ - (visits θ hθ).workAt 0 := by
  rw [hr, hr, one_visit]
  push_cast
  linarith

/-- Debt is intake to date less remaining reserve and paid visits.
Use the same global trace across cycle boundaries. Its residual vanishes
identically under the phase price, so no new reserve or bound is supplied.
This verifies a price convention, not a derivation of a unit price from
persistence. -/
theorem priced_visits (R : ℕ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hr : ∀ t : ℕ, R t = (t : ℝ) * (Real.pi - θ)) :
    (∑ i, (visits θ hθ).price i) / (Delta : ℝ) = θ ∧
    (∑ i, (visits θ hθ).price i) = Real.pi * (Delta : ℝ) - R Delta := by
  let q := fun (n : ℕ) (i : Fin (Delta + 1)) =>
    let t := n * Delta + i.val
    (t : ℝ) * Real.pi - R t - (t : ℝ) * θ
  have zero (n i) : q n i = 0 := by
    dsimp [q]
    rw [hr]
    ring
  have h := (visits θ hθ).priced_phase (phase := θ) (C := 0) (by decide) q
    (fun n t => by rw [zero, zero, one_visit]; ring)
    (fun n => by rw [zero, zero])
    (fun n => by rw [zero]; exact ⟨le_rfl, le_rfl⟩)
  refine ⟨h, ?_⟩
  rw [(div_eq_iff (by norm_num : (Delta : ℝ) ≠ 0)).mp h, hr]
  ring

end ParticleSubstrate.PhaseBilling
