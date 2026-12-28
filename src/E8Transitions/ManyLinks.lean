import E8Transitions.LinkLadder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Light on many links: how much fits in one wave?

`LinkLadder` has the exact weight of a step up for one link phase, and a ceiling by number. Here is the same for a wave on many links. The links hold whole numbers, `X` is the array of these numbers, and a loop `t` adds its vector `b t`. A wave of light is read by an additive number `F` of the array. The part of loop `t` in it is its circulation `F (b t)`.

* `exact_weight`: **the weight of raising is the weight of lowering, and one, less the loss.** The loss is the mean of `1 − cos` of the flux over all loops, each with its share in the wave. This is exact, for each state with finitely many arrays, on each set of links and loops.
* `per_place`: if no loop has more than `κ` times the mean share, the loss is at most `κ E / (B N)`, for the bill `E`, the stiffness `B` and `N` loops.

**So the loss goes by the light at a place, and not by the light in the wave.** A wave that is spread over twice as many places holds twice as much light before the same loss (`room`). A large region in step has no top of its own.

**Limits.** This is the weight for all states that a step up reaches, together. That a wave with light in it goes up to one state is a premise, as in `LinkLadder.ladder`.
-/

noncomputable section
namespace E8Transitions.ManyLinks
open LinkLadder

variable {X T : Type*} [AddCommGroup X] [Fintype T]

/-- The size of a state, and its overlap with itself after the loop `c`. -/
def size (v : X → ℂ) : ℝ := ∑' j, LinkLadder.sq (v j)
def overlap (v : X → ℂ) (c : X) : ℝ := ∑' j, ((v j).re * (v (j + c)).re + (v j).im * (v (j + c)).im)

/-- One loop of the force, and the two ladder steps. -/
def lower (x : ℝ) (F : X →+ ℝ) (b : T → X) (v : X → ℂ) (j : X) : ℂ := (x * F j : ℝ) * v j + force F b v j
def raise (x : ℝ) (F : X →+ ℝ) (b : T → X) (v : X → ℂ) (j : X) : ℂ := (x * F j : ℝ) * v j - force F b v j

/-- The part of the mean of number times force that one loop has. -/
def part (F : X →+ ℝ) (v : X → ℂ) (c j : X) : ℝ := F j * ((v j).re * (v (j + c)).re + (v j).im * (v (j + c)).im)

omit [AddCommGroup X] in
theorem fin_left {v : X → ℂ} (fin : v.support.Finite) (g : X → ℝ) (zero : ∀ j, v j = 0 → g j = 0) : Summable g :=
  summable_of_hasFiniteSupport (fin.subset fun j h hj => h (zero j hj))

theorem part_sum {v : X → ℂ} (fin : v.support.Finite) (F : X →+ ℝ) (c : X) : Summable (part F v c) := fin_left fin _ fun j h => by simp [part, h]
theorem over_sum {v : X → ℂ} (fin : v.support.Finite) (c : X) : Summable fun j => (v j).re * (v (j + c)).re + (v j).im * (v (j + c)).im := fin_left fin _ fun j h => by simp [h]

/-- **One loop forward and one back give the circulation times the overlap.** -/
theorem back {v : X → ℂ} (fin : v.support.Finite) (F : X →+ ℝ) (c : X) : ∑' j, part F v (-c) j = ∑' j, part F v c j + F c * overlap v c := by
  rw [← (Equiv.addRight c).tsum_eq (part F v (-c)), overlap, ← tsum_mul_left, ← (part_sum fin F c).tsum_add ((over_sum fin c).mul_left _)]
  refine tsum_congr fun j => ?_
  simp only [part, Equiv.coe_addRight, add_neg_cancel_right, map_add]
  ring

theorem local_step (x : ℝ) (F : X →+ ℝ) (b : T → X) (v : X → ℂ) (j : X) :
    LinkLadder.sq (raise x F b v j) - LinkLadder.sq (lower x F b v j) = ∑ t, 2 * x * F (b t) * (part F v (-b t) j - part F v (b t) j) := by
  have e : LinkLadder.sq (raise x F b v j) - LinkLadder.sq (lower x F b v j) = -4 * (x * F j) * ((v j).re * (force F b v j).re + (v j).im * (force F b v j).im) := by
    simp [LinkLadder.sq, raise, lower]; ring
  rw [e, force, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have r : ∀ z : ℂ, ((F (b t) : ℂ) * z / 2).re = F (b t) * z.re / 2 ∧ ((F (b t) : ℂ) * z / 2).im = F (b t) * z.im / 2 := fun z => by
    exact ⟨by simp, by simp⟩
  rw [(r _).1, (r _).2, part, part, ← sub_eq_add_neg]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-- The mean of `1 − cos` of the flux of one loop. -/
def bend (v : X → ℂ) (c : X) : ℝ := size v - overlap v c

/-- **The exact weight on many links.** -/
theorem exact_weight {x : ℝ} (hx : 0 < x) (F : X →+ ℝ) (b : T → X) (live : 0 < ∑ t, F (b t) ^ 2) {v : X → ℂ} (fin : v.support.Finite) (unit : size v = 1) :
    (∑' j, (LinkLadder.sq (raise x F b v j) - LinkLadder.sq (lower x F b v j))) / (2 * x * ∑ t, F (b t) ^ 2) = 1 - loss F b fun t => bend v (b t) := by
  have s : ∀ t, Summable fun j => 2 * x * F (b t) * (part F v (-b t) j - part F v (b t) j) := fun t => ((part_sum fin F _).sub (part_sum fin F _)).mul_left _
  simp_rw [local_step]
  rw [Summable.tsum_finsetSum fun t _ => s t]
  have each : ∀ t, ∑' j, 2 * x * F (b t) * (part F v (-b t) j - part F v (b t) j) = 2 * x * (F (b t) ^ 2 * (1 - bend v (b t))) := fun t => by
    rw [tsum_mul_left, (part_sum fin F _).tsum_sub (part_sum fin F _), back fin, bend, unit]; ring
  simp_rw [each]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by positivity : 2 * x ≠ 0), loss, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq live.ne']
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The bend is not below zero. -/
theorem bend_nonneg {v : X → ℂ} (fin : v.support.Finite) (c : X) : 0 ≤ bend v c := by
  have s : Summable fun j => LinkLadder.sq (v j) := fin_left fin _ fun j h => by simp [LinkLadder.sq, h]
  have s' : Summable fun j => LinkLadder.sq (v (j + c)) := ((Equiv.addRight c).summable_iff (f := fun j => LinkLadder.sq (v j))).2 s
  have e : size v = ∑' j, LinkLadder.sq (v (j + c)) := ((Equiv.addRight c).tsum_eq fun j => LinkLadder.sq (v j)).symm
  have two : 2 * overlap v c ≤ size v + size v := by
    have both : ∑' j, (LinkLadder.sq (v j) + LinkLadder.sq (v (j + c))) = size v + size v := by
      rw [s.tsum_add s', ← e]; rfl
    rw [← both, overlap, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) ((over_sum fin c).mul_left 2) (s.add s')
    simp only [LinkLadder.sq]; nlinarith [sq_nonneg ((v j).re - (v (j + c)).re), sq_nonneg ((v j).im - (v (j + c)).im)]
  unfold bend; linarith

/-- **The loss is that of the light at a place.** -/
theorem per_place [Nonempty T] (F : X →+ ℝ) (b : T → X) (live : 0 < ∑ t, F (b t) ^ 2) {v : X → ℂ} (fin : v.support.Finite) {κ B E : ℝ} (hB : 0 < B)
    (even : ∀ t, F (b t) ^ 2 ≤ κ * ((∑ t, F (b t) ^ 2) / Fintype.card T)) (bill : B * ∑ t, bend v (b t) ≤ E) :
    loss F b (fun t => bend v (b t)) ≤ κ * E / (B * Fintype.card T) := by
  have n0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have k0 : 0 ≤ κ := by
    obtain ⟨t⟩ := ‹Nonempty T›
    by_contra h
    nlinarith [even t, sq_nonneg (F (b t)), mul_pos (neg_pos.2 (not_le.1 h)) (div_pos live n0)]
  have less : ∑ t, bend v (b t) ≤ E / B := by rw [le_div_iff₀ hB]; linarith
  unfold loss
  rw [div_le_iff₀ live]
  calc ∑ t, F (b t) ^ 2 * bend v (b t) ≤ ∑ t, κ * ((∑ t, F (b t) ^ 2) / Fintype.card T) * bend v (b t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (even t) (bend_nonneg fin _)
    _ = κ * ((∑ t, F (b t) ^ 2) / Fintype.card T) * ∑ t, bend v (b t) := (Finset.mul_sum _ _ _).symm
    _ ≤ κ * ((∑ t, F (b t) ^ 2) / Fintype.card T) * (E / B) := mul_le_mul_of_nonneg_left less (by positivity)
    _ = κ * E / (B * Fintype.card T) * ∑ t, F (b t) ^ 2 := by field_simp

/-- **How much light a wave holds before the loss is `δ`**: the bill may grow with the number of loops. -/
theorem room [Nonempty T] (F : X →+ ℝ) (b : T → X) (live : 0 < ∑ t, F (b t) ^ 2) {v : X → ℂ} (fin : v.support.Finite) {κ B δ : ℝ} (hB : 0 < B) (hk : 0 < κ)
    (even : ∀ t, F (b t) ^ 2 ≤ κ * ((∑ t, F (b t) ^ 2) / Fintype.card T)) (bill : B * ∑ t, bend v (b t) ≤ δ * B / κ * Fintype.card T) :
    loss F b (fun t => bend v (b t)) ≤ δ := by
  have n0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  refine (per_place F b live fin hB even bill).trans_eq ?_
  field_simp

end E8Transitions.ManyLinks
