import E8Action.Execution.RestProtocol
import E8Action.Execution.VacuumCell
import PersistenceMechanics.Upkeep
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# What it takes to keep a node, for one refresh

**Three objects.**

| Object | What it is | Its demand for one refresh |
| --- | --- | --- |
| Vacuum node | A line, or a cell of sixteen, with its update. The background on it does not change (`VacuumCell`) | `0` for the background (`VacuumCell.reference_persists`) |
| Rest record | One amplitude on the two walls of a site, **carried by** a node that already works (`RestProtocol.restRecord`) | `√(d² + 1)` (`rest_bill`) |
| Minimal defect | A record with a boundary of its own, in the six-term sum `E8Substrate.Impedance` | `Z = α⁻¹`, on PM-1's reading |

**So `Z` is not the price of a node.**
* `below_index`: at `d = 1` and the physical tick the rest record has all six pillars and takes `√2`. This is less than `2`, and `Z` is above `137`.
* `vacuum_below_index`: the background has the two pillars that it owes and takes nothing.
* This does not contradict `Z`. `Z` counts the expected transitions of another object. Nothing here changes it.
* `index_over_line`: `Z` is a little more than one line gives in one refresh, and less than two give. So **if** `Z` were a demand of phase, one line could not pay it (`index_needs_two`). The rest record is on one line and lasts.

**What the zero of the background means.** Three things are kept apart.

| | Status |
| --- | --- |
| No excitation above the background | Derived. The background is a zero mode, and the update leaves it as it is (`ModeRecord.stationary_fixed`) |
| No extra bill for the background | Put in. The demand of `VacuumCell.model` is a free number (`demand_is_given`), and `1 0` sets it to zero |
| No work of the whole node | **Not derived.** `zero_is_relative`: a common rate `c` for all states adds `c` to each bill and changes no state but by a common phase. So the model can not see it |

**What a turn of the clock gives.** Room for `π` of phase on each line at each tick, which is a limit of what can be told apart (`AlignedRestPhase.line_phase_bound`). It is no work and no fuel.

**What is not used is not saved.**
* `reserve_is_clock`: the reserve of the rest record reads the count of ticks and not the amplitude.
* `clock_unread`: the update of the amplitude does not read this count. So the reserve is a reading that nothing uses, and no provision.
* `amplitude_keeps_none`: no continuous reading of the amplitude gains the same amount at each tick. So the amplitude has no store in it.
* `clock_no_way_back`: the count of ticks starts at zero, and this state has no state before it. So it is a count that an observer keeps, and no register of a world that loses nothing.
-/

noncomputable section
namespace E8Action.Execution.NodeBill
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity E8Substrate RestProtocol Filter

/-- The physical tick. -/
def tick : ℝ := ClockScale.recordTick.electronUnits

theorem tick_eq : tick = 1 / 43 := by
  show 1 / (E8Values.Delta : ℝ) = _
  rw [E8Values.Delta_eq]; norm_num

/-- **The phase that a rest record takes in one refresh.** -/
theorem rest_bill (d : ℝ) (hd : d ≠ 0) (h : 0 < tick) : (E8Values.Delta : ℝ) * (restRecord d hd tick h).model.demand = Real.sqrt (d ^ 2 + 1) := by
  show (E8Values.Delta : ℝ) * (restEnergy d * tick) = restEnergy d
  rw [tick_eq, E8Values.Delta_eq]; push_cast; ring

/-- **A whole record far below `Z`.** All six pillars at `d = 1`, with less than two units for one refresh. -/
theorem below_index (h : 0 < tick) :
    (let m := (restRecord 1 one_ne_zero tick h).model
     Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m) ∧
    (E8Values.Delta : ℝ) * (restRecord 1 one_ne_zero tick h).model.demand < 2 ∧ 137 < geometricIndex := by
  have two : Real.sqrt (1 ^ 2 + 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨restRecord_six_pillars 1 one_ne_zero tick h ?_, ?_, ?_⟩
  · have : restEnergy 1 < 2 := two
    rw [tick_eq]; linarith [Real.pi_gt_three]
  · rw [rest_bill]; exact two
  · rw [geometricIndex_exact]
    have := Real.pi_gt_d6
    norm_num at this ⊢; linarith

/-- **The background takes nothing and lasts.** -/
theorem vacuum_below_index : StationaryNecessity.Persists (VacuumCell.model 1 0) ∧ (VacuumCell.model 1 0).demand = 0 ∧ 0 < geometricIndex :=
  ⟨VacuumCell.reference_persists, rfl, one_pos.trans geometricIndex_gt_one⟩

/-- **`Z` is more than one line gives in one refresh, and less than two give.** -/
theorem index_over_line : Real.pi * 43 < geometricIndex ∧ geometricIndex < 2 * (Real.pi * 43) := by
  rw [geometricIndex_exact]
  have := Real.pi_gt_three
  constructor <;> norm_num <;> linarith

/-- **If `Z` were a demand of phase, it would need two lines.** -/
theorem index_needs_two (n : ℕ) : StationaryNecessity.Persists (VacuumCell.model n (geometricIndex / 43)) ↔ 2 ≤ n := by
  rw [VacuumCell.persists_iff, div_le_iff₀ (by norm_num)]
  obtain ⟨lo, hi⟩ := index_over_line
  have pos := Real.pi_pos
  constructor
  · intro h
    by_contra no
    have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    nlinarith
  · intro h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-! ## What the zero means -/

/-- **The demand of the vacuum cell is what is put in.** -/
theorem demand_is_given (n : ℕ) (w : ℝ) : (VacuumCell.model n w).demand = w := rfl

/-- **A common rate for all states does not show.** It adds `c` to the rate of each mode, also to the rate zero of the background, and the state changes by a common phase only. -/
theorem zero_is_relative {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (v : ι → ℂ) (E c τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) :
    (H + (c : ℂ) • 1) *ᵥ v = ((E + c : ℝ) : ℂ) • v ∧
    ModeRecord.modeUpdate (H + (c : ℂ) • 1) τ *ᵥ v = Complex.exp (((-(c * τ) : ℝ) : ℂ) * Complex.I) • (ModeRecord.modeUpdate H τ *ᵥ v) := by
  have a : (H + (c : ℂ) • 1) *ᵥ v = ((E + c : ℝ) : ℂ) • v := by rw [add_mulVec, hv, smul_mulVec, one_mulVec, ← add_smul]; push_cast; rfl
  refine ⟨a, ?_⟩
  rw [ModeRecord.modeUpdate_mode _ _ _ _ a, ModeRecord.modeUpdate_mode _ _ _ _ hv, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ## The reserve is a count of ticks -/

/-- **The update does not read the count.** -/
theorem clock_unread (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (n m : ℕ) (ψ : ConcreteFermion.Sites → ℂ) : ((restRecord d hd τ hτ).tick (n, ψ)).2 = ((restRecord d hd τ hτ).tick (m, ψ)).2 := rfl

/-- **The reserve reads the clock**, and is the same for each amplitude. -/
theorem reserve_is_clock (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (n : ℕ) (ψ : ConcreteFermion.Sites → ℂ) :
    ((restRecord d hd τ hτ).read (n, ψ)).reserve = n * (Real.pi - restEnergy d * τ) := rfl

/-- **The first state of the clock has no state before it.** -/
theorem clock_no_way_back (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) : ¬Function.Surjective (restRecord d hd τ hτ).tick := fun h => by
  obtain ⟨s, hs⟩ := h (0, 0)
  exact Nat.succ_ne_zero s.1 (congrArg Prod.fst hs)

/-- **No store in the amplitude.** A continuous reading of a mode that gains the same amount at each tick gains nothing. -/
theorem amplitude_keeps_none {ι : Type} (v : ι → ℂ) (E τ : ℝ) {store : (ι → ℂ) → ℝ} (cont : Continuous store) {g : ℝ}
    (gain : ∀ t, store (ModeRecord.amplitude v E τ (t + 1)) = store (ModeRecord.amplitude v E τ t) + g) : g = 0 := by
  have h : ∀ t : ℕ, store (ModeRecord.amplitude v E τ t) = store (ModeRecord.amplitude v E τ 0) + t * g := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [gain, ih]; push_cast; ring
  have comp : IsCompact ((fun x : ℝ => store (Complex.exp ((x : ℂ) * Complex.I) • v)) '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨C, hC⟩ := comp.isBounded.exists_norm_le
  have bound (t : ℕ) : |store (ModeRecord.amplitude v E τ t)| ≤ C := by
    have per : Function.Periodic (fun x : ℝ => store (Complex.exp ((x : ℂ) * Complex.I) • v)) (2 * Real.pi) := fun x => by
      dsimp only
      rw [show ((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I = x * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ Real.two_pi_pos (-(E * τ * t))
    have := hC _ ⟨y, Set.Ico_subset_Icc_self hy, rfl⟩
    rw [Real.norm_eq_abs] at this
    dsimp only at this e
    rw [← e] at this
    exact this
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / |g|)
  rw [div_lt_iff₀ (abs_pos.2 ne)] at hn
  have a := bound n
  have b := bound 0
  have k : (n : ℝ) * g = store (ModeRecord.amplitude v E τ n) - store (ModeRecord.amplitude v E τ 0) := by rw [h n]; ring
  have := abs_sub (store (ModeRecord.amplitude v E τ n)) (store (ModeRecord.amplitude v E τ 0))
  rw [← k, abs_mul, Nat.abs_cast] at this
  linarith

end E8Action.Execution.NodeBill
