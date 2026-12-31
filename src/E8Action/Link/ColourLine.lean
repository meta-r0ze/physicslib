import E8Action.D4Gauge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# What does a long line of colour cost?

A line of colour on the silent links goes on over the triangles that cross the clock. Each triangle has the mean colour `u` and gives this factor. A link of the line asks for two triangles in a step (`TickTransfer.two_or_four`).

* `pairs`, `two_lines`: **a straight line has two ways to go on, and no more, for each length.** Four forward roots serve a link, and they are two and two: one of them less the other is the link itself, so the two give the same line.
* `straight`: `L` links that end `L` roots away are all this root. So a line along a root can not bend with no more links.
* `long`: **so the rate for a link of a long straight line is `−2 log u`.** The ways count once for the line, and not once for a link.
* `tetra`: each triangle is a side of three tetrahedra. So the first correction gives a triangle the factor `1 + 3 u²`.
* `block`: a triangle of `n` links on a side holds `n²` triangles, and its colour goes as `u^(n²)`. **So at a bill with a small `u` the flux is wild from the first links on, and the length of this bill is one link.**
* `centre_not_small`: the three of the centre of colour alone have the mean `0.72` or more at the bill `1/2`. They are no guide for all of colour, where `u = 0.093`.

**By number** (`tools/colour_line.py`), with a triangle read once, `w = 1/2`:

| | |
| --- | --- |
| `u` for one triangle | `0.0934` |
| The colour of a triangle, first correction | `0.0959` |
| The same, all links of a small D4 lattice drawn by chance | `0.0967 ± 0.0001` |
| Rate for a link along a root | `4.74`, and `4.69` with the first correction |

So at this bill the count of triangles is good to one or two parts in a hundred, and **a link with the colour of a quark costs `4.7` for a step.** The weak waves of `CoupledStep` (`8/3`) are not near this bill. In other directions a line has more ways, `2.5` for a link along an axis. For a unit of length the rate is `3.3` along a root and `3.8` or `3.9` in the other directions that were tried.

**What the length means.** A nucleon held by these lines is about one link wide. If a link is far smaller than a nucleon, the bill of a triangle for one link has to be far larger than `1/2`. The bill `1/2` is for one set of readers, and that is the least there can be (`E8Transitions.Readers.at_most`). So these numbers are for links as long as colour reaches.

**Limits.** That the whole count of triangles goes to a sum with this first term is by number and not proved. The factor `u` for each triangle is taken in `long` and `block`.
-/

noncomputable section
namespace E8Action.ColourLine
open D4Gauge Filter Topology

/-- A forward root less the silent link is a forward root again, if their product is one. It has the product minus one. -/
theorem pairs {t r : Fin 4 → ℤ} (ht : dot t t = 2) (hr : dot r r = 2) (silent : r 0 = 0) (ahead : t 0 = 1) (one : dot t r = 1) :
    dot (t - r) (t - r) = 2 ∧ (t - r) 0 = 1 ∧ dot (t - r) r = -1 := by
  simp only [dot, Fin.sum_univ_four, Pi.sub_apply] at *
  refine ⟨by linear_combination ht + hr - 2 * one, by rw [ahead, silent]; norm_num, by linear_combination one - hr⟩

/-- **Two lines.** -/
theorem two_lines : ∀ r ∈ roots, vec r 0 = 0 → (roots.filter fun t => vec t 0 = 1 ∧ dot (vec t) (vec r) = 1).card = 2 := by
  decide +kernel

theorem dot_top {s r : Fin 4 → ℤ} (hs : dot s s = 2) (hr : dot r r = 2) : dot s r ≤ 2 ∧ (dot s r = 2 → s = r) := by
  have d : dot (s - r) (s - r) = 4 - 2 * dot s r := by
    simp only [dot, Fin.sum_univ_four, Pi.sub_apply] at *
    linear_combination hs + hr
  have p : 0 ≤ dot (s - r) (s - r) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨by omega, fun h => ?_⟩
  have z : dot (s - r) (s - r) = 0 := by omega
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg ((s - r) i)).1 z i (Finset.mem_univ _)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- **A line along a root is straight.** -/
theorem straight {L : ℕ} {r : Fin 4 → ℤ} (hr : dot r r = 2) (s : Fin L → Fin 4 → ℤ) (hs : ∀ i, dot (s i) (s i) = 2) (ends : ∑ i, s i = (L : ℤ) • r) :
    ∀ i, s i = r := by
  have all : ∑ i, dot ((s i)) (r) = (L : ℤ) * dot r r := by
    have h := congrArg (fun v => dot v r) ends
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h ⊢
    rw [Finset.sum_comm, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have zero : ∑ i, (2 - dot ((s i)) (r)) = 0 := by
    rw [Finset.sum_sub_distrib, all, hr]; simp
  intro i
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by linarith [(dot_top (hs i) hr).1]).1 zero i (Finset.mem_univ _)
  exact (dot_top (hs i) hr).2 (by linarith)

/-- **Three tetrahedra for each triangle.** -/
theorem tetra : ∀ a ∈ roots, ∀ b ∈ roots, dot (vec a) (vec b) = 1 → (roots.filter fun c => dot (vec c) (vec a) = 1 ∧ dot (vec c) (vec b) = 1).card = 3 := by
  decide +kernel

/-- **The rate for a link of a long line**, with two ways and two triangles for each link. -/
theorem long {u : ℝ} (hu : 0 < u) : Tendsto (fun L : ℕ => -Real.log (2 * u ^ (2 * L)) / L) atTop (𝓝 (-2 * Real.log u)) := by
  have a : Tendsto (fun L : ℕ => -2 * Real.log u - Real.log 2 / L) atTop (𝓝 (-2 * Real.log u - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Real.log_mul (by norm_num) (pow_pos hu _).ne', Real.log_pow]
  push_cast
  field_simp
  ring

/-- **A large triangle has no colour left**, if one triangle keeps less than all. -/
theorem block {u : ℝ} (hu : 0 ≤ u) (small : u < 1) : Tendsto (fun n : ℕ => u ^ (n ^ 2)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hu small).comp (tendsto_pow_atTop (by norm_num))

/-- The centre alone: a turn has the bill `9/4` at `w = 1/2`, and there are two of them. -/
theorem centre_not_small : (0.72 : ℝ) < (1 - Real.exp (-(9 / 4))) / (1 + 2 * Real.exp (-(9 / 4))) := by
  have e : (9 : ℝ) < Real.exp (9 / 4) := by
    have a := Real.exp_one_gt_d9
    have b := Real.add_one_le_exp (1 / 4 : ℝ)
    have c : Real.exp (9 / 4) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 4) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [c]
    have d : (7.3 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith
  have f : Real.exp (-(9 / 4)) < 1 / 9 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) e
  have g := Real.exp_pos (-(9 / 4) : ℝ)
  rw [lt_div_iff₀ (by linarith)]
  linarith

end E8Action.ColourLine
