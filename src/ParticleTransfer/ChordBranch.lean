import ParticleTransfer.SpectralGapOrder
import E8Substrate.Impedance
import E8Substrate.E8Values
import Mathlib.Tactic

/-!
# The chord branch is a conditional time window

For supplied energies, tStar = pi/(e2-e0). A positive elapsed parameter is
in one monotone chord branch exactly when t <= tStar. Energy conservation
and unitary aligned factors do not bound the physical spread or choose t.
The Delta specialization below uses the canonical FRAME COUNT in the same
abstract phase units. It is not a theorem that one physical tick takes 43
electron time units. Physical time still uses E8Substrate.ClockScale.TickDuration.
The spread bound and selected invariant wall-mode embedding are not derived here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ParticleTransfer.ChordBranch
open SpectralGapOrder RelativeFrameCost TransferWorkLaw

/-- **The maximal admissible tick**: the largest `t` that keeps the extreme
splitting inside one chord branch. -/
def tStar (e : Fin 3 → ℝ) : ℝ := Real.pi / (e 2 - e 0)

/-- A strictly increasing spectrum gives a positive maximal tick. -/
theorem tStar_pos (e : Fin 3 → ℝ) (h02 : e 0 < e 2) : 0 < tStar e := by
  unfold tStar
  exact div_pos Real.pi_pos (by linarith)

/-- At the maximal tick the branch condition holds with equality. -/
theorem branch_at_tStar (e : Fin 3 → ℝ) (h02 : e 0 < e 2) :
    tStar e * (e 2 - e 0) ≤ Real.pi := by
  unfold tStar
  rw [div_mul_cancel₀ _ (by linarith)]

/-- **The branch condition is exactly `t ≤ tStar`.** Any positive tick no larger
than the maximal tick keeps the whole spectrum in one chord branch. -/
theorem branch_at_tick_le (e : Fin 3 → ℝ) (t : ℝ) (_ht : 0 < t) (h02 : e 0 < e 2)
    (hle : t ≤ tStar e) :
    t * (e 2 - e 0) ≤ Real.pi := by
  have hpos : 0 < e 2 - e 0 := by linarith
  have h1 : t * (e 2 - e 0) ≤ tStar e * (e 2 - e 0) :=
    mul_le_mul_of_nonneg_right hle hpos.le
  have h2 : tStar e * (e 2 - e 0) ≤ Real.pi := branch_at_tStar e h02
  linarith

/-- **The converse:** any tick outside the window breaks the branch condition. -/
theorem branch_iff_tick_le (e : Fin 3 → ℝ) (t : ℝ) (ht : 0 < t) (h02 : e 0 < e 2) :
    t * (e 2 - e 0) ≤ Real.pi ↔ t ≤ tStar e := by
  constructor
  · intro h
    unfold tStar
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact branch_at_tick_le e t ht h02

/-! ## Putting the frame count Delta = 43 inside the window -/


/-- The frame count is positive. -/
theorem frame_count_pos : 0 < (E8Substrate.E8Values.Delta : ℝ) := by
  norm_num [E8Substrate.E8Values.Delta, E8Substrate.baseline]

/-- **The frame count sits inside the window** when the spectral spread is at most
`π/43`. -/
theorem frame_count_in_window (e : Fin 3 → ℝ) (h02 : e 0 < e 2)
    (hspread : e 2 - e 0 ≤ Real.pi / (E8Substrate.E8Values.Delta : ℝ)) :
    (E8Substrate.E8Values.Delta : ℝ) ≤ tStar e := by
  unfold tStar
  rw [le_div_iff₀ (by linarith)]
  have hc : 0 < (E8Substrate.E8Values.Delta : ℝ) := frame_count_pos
  calc (E8Substrate.E8Values.Delta : ℝ) * (e 2 - e 0) ≤ (E8Substrate.E8Values.Delta : ℝ) * (Real.pi / (E8Substrate.E8Values.Delta : ℝ)) :=
        mul_le_mul_of_nonneg_left hspread hc.le
    _ = Real.pi := by field_simp

/-- **The branch condition follows from the frame count and the spread
bound** — no independent `hband` hypothesis. -/
theorem frame_count_branch_condition (e : Fin 3 → ℝ) (h02 : e 0 < e 2)
    (hspread : e 2 - e 0 ≤ Real.pi / (E8Substrate.E8Values.Delta : ℝ)) :
    (E8Substrate.E8Values.Delta : ℝ) * (e 2 - e 0) ≤ Real.pi :=
  branch_at_tick_le e (E8Substrate.E8Values.Delta : ℝ) frame_count_pos h02 (frame_count_in_window e h02 hspread)

/-- **The window is nonempty**: a positive tick always exists that keeps the
spectrum in one chord branch. The branch hypothesis is never vacuous. -/
theorem window_nonempty (e : Fin 3 → ℝ) (h02 : e 0 < e 2) :
    ∃ t : ℝ, 0 < t ∧ t * (e 2 - e 0) ≤ Real.pi :=
  ⟨tStar e, tStar_pos e h02, branch_at_tStar e h02⟩

/-- **The branch hypothesis is discharged at `tStar`.** Feeding the maximal tick
into `SpectralGapOrder.extreme_is_widest` shows the extreme pair is the widest
without any standing `hband` assumption — the window computed here supplies it. -/
theorem extreme_is_widest_at_tStar (e : Fin 3 → ℝ)
    (h01 : e 0 < e 1) (h12 : e 1 < e 2) :
    gap (eigenphase e (tStar e)) 0 1 < gap (eigenphase e (tStar e)) 0 2 ∧
      gap (eigenphase e (tStar e)) 1 2 < gap (eigenphase e (tStar e)) 0 2 := by
  have h02 : e 0 < e 2 := lt_trans h01 h12
  exact extreme_is_widest e (tStar e) (tStar_pos e h02) h01 h12 (branch_at_tStar e h02)

/-- **The least-work route is an adjacent pair at `tStar`**, again with the branch
condition supplied by the window rather than assumed. -/
theorem route_at_tStar (e : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (h01 : e 0 < e 1) (h12 : e 1 < e 2)
    (hsplit : splitting e (tStar e) 0 1 < splitting e (tStar e) 1 2)
    (hmin : frameCost (Matrix.diagonal (eigenphase e (tStar e))) B
        = gap (eigenphase e (tStar e)) 0 1 * totalWeight B / 12) :
    pairWeight B 1 2 = 0 ∧ pairWeight B 0 2 = 0 := by
  have h02 : e 0 < e 2 := lt_trans h01 h12
  exact route_is_tightest_adjacent e (tStar e) B (tStar_pos e h02) h01 h12
    (branch_at_tStar e h02) hsplit hmin

/-- The window threshold `π/43` is a concrete positive number. -/
theorem spread_threshold_pos : 0 < Real.pi / (E8Substrate.E8Values.Delta : ℝ) :=
  div_pos Real.pi_pos frame_count_pos

/-- The threshold is exactly `π/43`. -/
theorem spread_threshold_eq : Real.pi / (E8Substrate.E8Values.Delta : ℝ) = Real.pi / 43 := by
  norm_num [E8Substrate.E8Values.Delta, E8Substrate.baseline]

end ParticleTransfer.ChordBranch
