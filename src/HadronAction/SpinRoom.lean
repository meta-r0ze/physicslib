import E8Transitions.RootHop
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Bounds.Basic

/-!
# How big can the gap from the nucleon to the Δ be, if only the hop sees the spin?

The hop of a quark has two parts: one with the way of the hop, which turns the spin, and the even one, which does not (`E8Transitions.RootHop.link`). All else in the total is blind to the spin: the bill of the links, of the triangles, the mass and the exchange of colours. Then the least rates of the nucleon and of the Δ are alike without the first part (`HadronAction.ReturnRate.blind`). How far apart can the first part bring them?

* `apart`: **not more than two times its size**, at each strength of the links and at all orders. No small number is asked for.
* `one_way`, `mean_le`: for one root it is the price of a hop times a matrix with the square one, and the write on the link does not change a size. So twelve roots and three quarks give `36` prices of a hop at most.
* `too_small`: with one step along an axis in a tick this is `12.7` for a tick at most, and **`9/2` lines are `14.1`. So the hop can not give this gap**, in no order.
* `needs`: `9/2` lines ask for more than `1.1` hops of light in a tick. **The number `ρ` of hops in a tick is not derived** (`ParticleSubstrate.HopsPerUpdate`).
* `to_read`: who reads once for each hop needs more than `9/4` hops in a tick to tell `9/2` lines from none (`E8Action.TickReading.read_if_close`).
* `no_pace`: if a triangle is read once for each hop, all rates of the total grow with `ρ` together. Then **the gap times the size, in ticks of light, has no `ρ` in it**. `row_product`: the rows ask for `1.32` or more for this product. So a pace alone can not mend a gap that is too small.

A quark that hops and comes back leaves its spin as it was, for the square of `one_way` is one. So two hops of one quark do not see the spin of another.

By number, with one hop in a tick, the gap is far below the bound. The second order at one place gives about `4 · 10⁻⁵` for a tick (`E8Transitions.SpinWrite`, `tools/spin_contact.py`).

**Premises.** Only the hop sees the spin. The least rates are alike without it, in the two sets of states. The price of a hop is `ρ/(4√2)` for a tick.
-/

noncomputable section
namespace HadronAction.SpinRoom
open Finset Matrix

/-- **Two least rates that are alike come apart by two times the size of what is added.** `A` and `B` are the states of the nucleon and of the Δ, `f` is the mean of what is blind and `g` that of the rest. -/
theorem apart {X : Type*} {A B : Set X} {f g : X → ℝ} {b e x y : ℝ} (small : ∀ v ∈ A ∪ B, |g v| ≤ b) (hA : IsLeast (f '' A) e) (hB : IsLeast (f '' B) e)
    (hx : IsLeast ((fun v => f v + g v) '' A) x) (hy : IsLeast ((fun v => f v + g v) '' B) y) : |x - y| ≤ 2 * b := by
  have near {C : Set X} {z : ℝ} (sub : C ⊆ A ∪ B) (h : IsLeast (f '' C) e) (hz : IsLeast ((fun v => f v + g v) '' C) z) : |z - e| ≤ b := by
    obtain ⟨⟨v, hv, r⟩, low⟩ := h
    obtain ⟨⟨w, hw, s⟩, lo⟩ := hz
    have a := lo ⟨v, hv, rfl⟩
    have c := low ⟨w, hw, rfl⟩
    have p := abs_le.1 (small v (sub hv))
    have q := abs_le.1 (small w (sub hw))
    simp only at a s
    rw [abs_le]; constructor <;> linarith
  have p := abs_le.1 (near Set.subset_union_left hA hx)
  have q := abs_le.1 (near Set.subset_union_right hB hy)
  rw [abs_le]; constructor <;> linarith

open E8Action.PinAction in
/-- The part of a hop with the way: its square is one. -/
theorem one_way {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) : spatial n * spatial n = 1 ∧ (spatial n)ᴴ = spatial n := by
  refine ⟨?_, spatial_hermitian n⟩
  rw [spatial_square, unit, Complex.ofReal_one, one_smul]

/-- A sum of moves, each of the size `c` or less, has a mean of `N c` or less. -/
theorem mean_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} (s : Finset ι) (T : ι → V →L[ℂ] V) {c : ℝ} (h : ∀ i ∈ s, ‖T i‖ ≤ c)
    (v : V) (unit : ‖v‖ = 1) : ‖inner ℂ v ((∑ i ∈ s, T i) v)‖ ≤ s.card * c := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [unit, one_mul]
  refine ((∑ i ∈ s, T i).le_opNorm v).trans ?_
  rw [unit, mul_one]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum h)

private theorem root_two : (1.414 : ℝ) < √2 ∧ √2 < 1.415 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **One step in a tick is too few**: two times three quarks, twelve roots and the price of a hop, against `9/2` lines. -/
theorem too_small : 2 * (3 * 12 * (1 / (4 * √2))) < 9 / 2 * Real.pi := by
  have r := root_two
  have p := Real.pi_gt_d2
  have : 1 / (4 * √2) < 1 / (4 * 1.414) := one_div_lt_one_div_of_lt (by norm_num) (by linarith [r.1])
  norm_num at this ⊢
  linarith

/-- **`9/2` lines ask for more than `1.1` hops of light in a tick.** -/
theorem needs {ρ : ℝ} (h : 9 / 2 * Real.pi ≤ 2 * (3 * 12 * (ρ / (4 * √2)))) : 1.1 < ρ := by
  have r := root_two
  have p := Real.pi_gt_d4
  have s : 0 < 4 * √2 := by linarith [r.1]
  have e : 2 * (3 * 12 * (ρ / (4 * √2))) = 72 * ρ / (4 * √2) := by ring
  rw [e, le_div_iff₀ s] at h
  nlinarith [mul_lt_mul_of_pos_right p s, r.1]

/-- **To read `9/2` lines with one read for each hop** the tick needs more than `9/4` hops. -/
theorem to_read {ρ : ℝ} (hρ : 0 < ρ) : 9 / 2 * Real.pi / ρ < 2 * Real.pi ↔ 9 / 4 < ρ := by
  rw [div_lt_iff₀ hρ]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- **The pace drops out.** `g` is the gap for each hop and `l` the size in links. For `ρ` hops in a tick the gap is `ρ g` and light takes `l/ρ` ticks over the size. -/
theorem no_pace {ρ : ℝ} (hρ : ρ ≠ 0) (g l : ℝ) : (ρ * g) * (l / ρ) = g * l := by
  field_simp

/-- The rows: a gap of `9/2` lines, and the size `4/m` with the mass `m/43` for a tick. For a mass of `1836` to `1837` the product is `1.32` to `1.33`. -/
theorem row_product {m : ℝ} (low : 1836 ≤ m) (high : m ≤ 1837) : 1.32 < 9 / 2 * Real.pi * (4 / (m / 43)) ∧ 9 / 2 * Real.pi * (4 / (m / 43)) < 1.33 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have e : 9 / 2 * Real.pi * (4 / (m / 43)) = 774 * Real.pi / m := by field_simp; ring
  rw [e, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> linarith

end HadronAction.SpinRoom
