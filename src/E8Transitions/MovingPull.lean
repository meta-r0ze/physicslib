import E8Transitions.Neighbours
import E8Transitions.OneLaw
import E8Action.LinearGravity

/-!
# How a node that moves pulls

`OneLaw` uses the pull of a load at rest (`E8Action.CapacityMetric`) for nodes that move. Is this right?

**The load does not depend on the motion.** `Splitting.rootList_roots`: each of the 22 ticks costs one minimum, whether it stays, goes to a corner or goes along an axis. So a node uses the same capacity in each tick, at rest or in motion.

**A field that is there at once moves with its load.** Let `lap φ = s` hold at each tick, as for a load at rest.
* `field_moves`: shift the load, and the shifted field is the field of the shifted load. The rule at a site has no place to prefer.
* `only_between`: so if two nodes take steps `u` and `w`, the pull of one on the other after `n` ticks depends only on what is between them, `z + n (w − u)`. **A common motion does not show.** At each tick the pull is that of a load at rest at the place where the node is now.

**The pull has no wave of its own.** Let the ripples of the lattice change with time in any way. `H μ ν i j` is the second difference of `h i j` along `μ` and `ν`, and axis `0` is time.
* `load_now`: the part of the gravity law that reads the load has **no difference in time at all**. So the load at a tick fixes this part of the field at the same tick, whatever moved before. `flow_now`: the part that reads the flow of the load has at most one.
* `two_potentials`: let `Φ` slow the clocks and `Ψ` stretch space. Then the load gives the second differences of `Ψ` in space, by the static law. Where nothing pushes sideways, `Φ` and `Ψ` have the same mixed second differences in space.
* `no_scalar_wave`: with no load such a ripple that varies in space is zero. **What travels are the two waves across** (`E8Action.LinearGravity.null_waves`), and they carry no pull to a sky that is alike in all directions.
* This is as for light: the field at rest follows the charge exactly (`E8Action.TickLight.cost_gauss`), and only the waves across travel.

**A pull that travels by itself is ruled out.** `Travels`: `D² φ = c² (−lap φ + s)`. This was the premise here before. It has a third wave. `total`, `runs_away`: and on a closed lattice with a kept load its sum grows as the square of the time, so it passes each capacity.

**In an even sky.** `OneLaw.only_stretch`: with nothing left over (`E = 0`) the law of nodes that pull at once is `3H² = ρ + Λ`. This is also what the rule at a site gives with no slow motion assumed (`Growth.expansion_law`). So there the static law has no correction at all.

**Electric pull and push.** The static law of a charge has the same form (`E8Action.DipoleProbe.dipole_energy`), with charges of both signs.
* A closed lattice has a field only for a total charge of zero (`E8Action.ResponseLaw.response_source_neutral`). An even mix of both signs has no field at any site (`Pull.even_is_flat`). **So the electric force does not act on the growth of the whole.** It holds small things together, and there it is far stronger.
* A load is never negative, so loads add up. That is why the pull of loads is what is left at large distances.

**Premises:** those of `E8Action.LinearGravity`: relabelling costs nothing, and the ripples are small. That `Φ` and `Ψ` are the form of the field of a load that moves slowly.
-/

noncomputable section
open Finset
namespace E8Transitions.MovingPull
open E8Substrate E8Substrate.Lattices TickSpeeds E8Action

variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- The three steps along the axes, as shifts by `d j`. -/
def axes (d : Fin 3 → X) (j : Fin 3) : Equiv.Perm X := Equiv.addRight (d j)

omit [Fintype X] [DecidableEq X] in
theorem weight_shift (d : Fin 3 → X) (u x y : X) : ResponseLaw.w (axes d) (x + u) (y + u) = ResponseLaw.w (axes d) x y := by
  have n (j : Fin 3) : SplitUpdate.Near (axes d j) (x + u) (y + u) ↔ SplitUpdate.Near (axes d j) x y := by
    have e (z : X) : (Equiv.addRight (d j)).symm z = z - d j := by simp [sub_eq_add_neg]
    simp only [SplitUpdate.Near, axes, Equiv.coe_addRight, e, add_right_comm _ u, add_sub_right_comm _ u, add_left_inj]
  have a : ResponseLaw.Adj (axes d) (x + u) (y + u) ↔ ResponseLaw.Adj (axes d) x y := or_congr (n 0) (or_congr (n 1) (n 2))
  unfold ResponseLaw.w
  by_cases h : ResponseLaw.Adj (axes d) x y
  · simp [h, a.2 h]
  · simp [h, mt a.1 h]

omit [DecidableEq X] in
theorem lap_shift (d : Fin 3 → X) (φ : X → ℝ) (u x : X) : ResponseLaw.lap (axes d) (fun y => φ (y - u)) x = ResponseLaw.lap (axes d) φ (x - u) := by
  simp only [ResponseLaw.lap, ResponseLaw.summand]
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  refine sum_congr rfl fun y _ => ?_
  have := weight_shift d u (x - u) y
  rw [sub_add_cancel] at this
  simp only [Equiv.coe_addRight, add_sub_cancel_right, this]

omit [DecidableEq X] in
/-- **The field moves with its load.** -/
theorem field_moves (d : Fin 3 → X) {φ s : X → ℝ} (h : ∀ x, ResponseLaw.lap (axes d) φ x = s x) (u x : X) : ResponseLaw.lap (axes d) (fun y => φ (y - u)) x = s (x - u) := by
  rw [lap_shift, h]

omit [Fintype X] [DecidableEq X] in
/-- **Only what is between two nodes counts.** `φ` is the field of the first at its start, at zero. The second starts at `z`. -/
theorem only_between (φ : X → ℝ) (z u w : X) (n : ℕ) : (fun y => φ (y - n • u)) (z + n • w) = φ (z + n • (w - u)) := by
  simp only [smul_sub, add_sub_assoc]

/-! ## The pull has no wave of its own -/

section Now
open LinearGravity

/-- **The load is read at the same tick.** Only differences in space are left, for each ripple that changes with time in any way. -/
theorem load_now {H : Axis → Axis → Ripple} (d : ∀ μ ν i j, H μ ν i j = H ν μ i j) (h : ∀ μ ν i j, H μ ν i j = H μ ν j i) :
    einstein (signs (-1)) H 0 0 = (H 1 2 1 2 + H 1 3 1 3 + H 2 3 2 3) - (H 1 1 2 2 + H 1 1 3 3 + H 2 2 1 1 + H 2 2 3 3 + H 3 3 1 1 + H 3 3 2 2) / 2 := by
  simp only [einstein, ricci, signs, Fin.sum_univ_four, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (d 0 1 1 0 + d 0 2 2 0 + d 0 3 3 0 + h 1 0 1 0 + h 2 0 2 0 + h 3 0 3 0) / 2 + (d 2 1 1 2 + d 3 1 1 3 + d 3 2 2 3 + h 1 2 2 1 + h 1 3 3 1 + h 2 3 3 2) / 2

/-- **The flow of the load has at most one difference in time.** -/
theorem flow_now {H : Axis → Axis → Ripple} (d : ∀ μ ν i j, H μ ν i j = H ν μ i j) (h : ∀ μ ν i j, H μ ν i j = H μ ν j i) :
    einstein (signs (-1)) H 0 1 = (H 0 2 1 2 + H 0 3 1 3 - H 0 1 2 2 - H 0 1 3 3 + H 1 2 0 2 + H 1 3 0 3 - H 2 2 0 1 - H 3 3 0 1) / 2 := by
  simp only [einstein, ricci, signs, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ite_eq_right (by decide), h 1 1 1 0, h 0 2 2 1, h 0 3 3 1, h 1 2 2 0, h 1 3 3 0, d 1 0 0 0]
  ring

/-- The ripple of a load: `-2Φ` in time and `-2Ψ` in each direction of space, from their second differences. -/
def slow (Φ Ψ : Axis → Axis → ℝ) : Axis → Axis → Ripple := fun μ ν i j => if i = j then (if i = 0 then -2 * Φ μ ν else -2 * Ψ μ ν) else 0

/-- **The static law at each tick.** -/
theorem two_potentials (Φ Ψ : Axis → Axis → ℝ) (hΨ : ∀ μ ν, Ψ μ ν = Ψ ν μ) (hΦ : ∀ μ ν, Φ μ ν = Φ ν μ) :
    einstein (signs (-1)) (slow Φ Ψ) 0 0 = 2 * (Ψ 1 1 + Ψ 2 2 + Ψ 3 3) ∧ ∀ j k : Axis, j ≠ 0 → k ≠ 0 → j ≠ k → einstein (signs (-1)) (slow Φ Ψ) j k = Ψ j k - Φ j k := by
  constructor
  · simp [einstein, ricci, signs, slow, Fin.sum_univ_four]; ring
  · intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp_all [einstein, ricci, signs, slow, Fin.sum_univ_four] <;>
      linarith [hΨ 1 2, hΨ 1 3, hΨ 2 3, hΦ 1 2, hΦ 1 3, hΦ 2 3]

/-- **No wave of the pull.** A ripple of this form with the symbols `p`, no load, and a change in space, is zero. -/
theorem no_scalar_wave {p : Vector} (hp : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≠ 0) (ψ : ℝ) (h : einstein (signs (-1)) (slow (fun μ ν => p μ * p ν * ψ) fun μ ν => p μ * p ν * ψ) 0 0 = 0) : ψ = 0 := by
  rw [(two_potentials _ _ (fun _ _ => by ring) (fun _ _ => by ring)).1] at h
  exact (mul_eq_zero.1 (show (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * ψ = 0 by linarith)).resolve_left hp

end Now

/-! ## A pull that travels by itself -/

/-- A field whose changes go with the speed `c`. The sign of `lap` is that of a sum of differences to the neighbours, `6 φ − Σ φ`. It is ruled out below. -/
def Travels (e : Fin 3 → Equiv.Perm X) (c : ℝ) (φ s : ℕ → X → ℝ) : Prop := ∀ t x, φ (t + 2) x - 2 * φ (t + 1) x + φ t x = c ^ 2 * (s (t + 1) x - ResponseLaw.lap e (φ (t + 1)) x)

omit [AddCommGroup X] in
/-- Its sum over a closed lattice is driven by the whole load, for ever. -/
theorem total {e : Fin 3 → Equiv.Perm X} {c N : ℝ} {φ s : ℕ → X → ℝ} (h : Travels e c φ s) (kept : ∀ t, ∑ x, s t x = N) (n : ℕ) :
    ∑ x, φ n x = ∑ x, φ 0 x + n * (∑ x, φ 1 x - ∑ x, φ 0 x) + c ^ 2 * N * (n * (n - 1) / 2) := by
  have step (t : ℕ) : ∑ x, φ (t + 2) x = 2 * ∑ x, φ (t + 1) x - ∑ x, φ t x + c ^ 2 * N := by
    have a := sum_congr (rfl : (univ : Finset X) = univ) fun x _ => h t x
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ResponseLaw.lap_sum_zero, kept] at a
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n a b => rw [step, a, b]; push_cast; ring

omit [AddCommGroup X] in
/-- **So it passes each capacity.** With a kept load above zero no bound `ν` for each site holds at all ticks. -/
theorem runs_away {e : Fin 3 → Equiv.Perm X} {c N : ℝ} {φ s : ℕ → X → ℝ} (h : Travels e c φ s) (kept : ∀ t, ∑ x, s t x = N) (hc : c ≠ 0) (hN : 0 < N) (ν : ℝ) : ∃ t x, ν < φ t x := by
  by_contra H
  push Not at H
  have top (t : ℕ) : ∑ x, φ t x ≤ Fintype.card X * ν := (sum_le_sum fun x _ => H t x).trans (by simp)
  set A := c ^ 2 * N with hA
  have pA : 0 < A := by positivity
  set B := |∑ x, φ 1 x - ∑ x, φ 0 x|
  set D := |Fintype.card X * ν - ∑ x, φ 0 x|
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + 2 * (B + D) / A)
  have b0 : 0 ≤ B := abs_nonneg _
  have d0 : 0 ≤ D := abs_nonneg _
  have n1 : (1 : ℝ) ≤ n := by have : 0 ≤ 2 * (B + D) / A := by positivity
                              linarith
  have k : 2 * (B + D) < A * (n - 1) := by
    have : 2 * (B + D) / A < n - 1 := by linarith
    have := (div_lt_iff₀ pA).1 this
    linarith
  have t := total h kept n
  have u := top n
  have l : -B ≤ ∑ x, φ 1 x - ∑ x, φ 0 x := neg_abs_le _
  have r : Fintype.card X * ν - ∑ x, φ 0 x ≤ D := le_abs_self _
  rw [← hA] at t
  nlinarith [mul_le_mul_of_nonneg_left l (by linarith : (0 : ℝ) ≤ n), mul_lt_mul_of_pos_left k (by linarith : (0 : ℝ) < n), mul_nonneg d0 (by linarith : (0 : ℝ) ≤ n - 1)]

end E8Transitions.MovingPull
