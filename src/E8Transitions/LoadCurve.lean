import E8Transitions.OneLaw
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# What the growth says without knowing the load

**Nothing fixes the load.** `any_load`: for each number `m` there is a world of `m` nodes that obeys the three requirements of PM, and `m` is kept for ever. So the amount is a part of the start, as is the relative step (`Still.lasting_iff`). It is not a number that is left to derive from the rule.

**But the load drops out.** Things start at one place and part, and they pull each other as the inverse square (`OneLaw`). There are two numbers without a unit: the rate times the age, and the slowing. Both depend on the load, on what is left of the steps, and on the time.
* `one_curve`: they depend on them only by one number `u`. So **there is one curve, with no free number**: the slowing is `slowingOf u = 1 / (2 (1 + u²))`, and the rate times the age is `ageOf u = √(1 + u²) (u √(1 + u²) − arsinh u) / u³`.
* `curve_point`: with `y = e^{2x}` a point of it is a fraction of `y` and `x`. For `y = 2ⁿ` only `log 2` is needed. `e8p --growth` prints these points beside the measured numbers.

| Slowing | 0 | 0.05 | 0.15 | 0.25 | 1/2 |
| --- | --- | --- | --- | --- | --- |
| Rate times age | 1 | 0.898 | 0.808 | 0.754 | 2/3 |

**So the growth on E8 has a test that needs no amount of matter:** the two measured numbers must lie on this curve. A slowing below zero is not on it.

**Premises:** those of `OneLaw`: the pull of the static field, no `Λ`, and one place at the start.
-/

noncomputable section
open Filter Topology
namespace E8Transitions.LoadCurve
open OneLaw PersistenceMechanics.Requirements

/-- **Each number of nodes is a world.** Each node keeps its step on a closed lattice. -/
theorem any_load (m L : ℕ) [NeZero L] : ∃ r : PMRequirements (Fin m → (Fin 3 → ZMod L) × (Fin 3 → ZMod L)), ∀ s i, r.step s i = ((s i).1 + (s i).2, (s i).2) := by
  have b : Function.Bijective fun (s : Fin m → (Fin 3 → ZMod L) × (Fin 3 → ZMod L)) i => ((s i).1 + (s i).2, (s i).2) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun s i => ((s i).1 - (s i).2, (s i).2), fun s => ?_, fun s => ?_⟩ <;> funext i <;> simp
  exact ⟨⟨_, fun _ => m, fun _ => Set.toFinite _, b.1, b.2⟩, fun _ _ => rfl⟩

/-- The time in units of the load, for the number `u`. -/
def age (u : ℝ) : ℝ := 2 * (u * √(1 + u ^ 2)) - 2 * Real.arsinh u

theorem age_deriv (u : ℝ) : HasDerivAt age (4 * u ^ 2 / √(1 + u ^ 2)) u := by
  have p : 0 < 1 + u ^ 2 := by positivity
  have s := Real.sq_sqrt p.le
  have q : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 p
  have r : HasDerivAt (fun u => √(1 + u ^ 2)) (u / √(1 + u ^ 2)) u := by
    refine ((((hasDerivAt_pow 2 u).const_add 1).sqrt p.ne')).congr_deriv ?_
    push_cast; field_simp
  refine ((((hasDerivAt_id' u).fun_mul r).const_mul 2).fun_sub ((Real.hasDerivAt_arsinh u).const_mul 2)).congr_deriv ?_
  field_simp
  rw [s]; ring

/-- The slowing on the curve. -/
def slowingOf (u : ℝ) : ℝ := 1 / (2 * (1 + u ^ 2))

/-- The rate times the age on the curve. -/
def ageOf (u : ℝ) : ℝ := √(1 + u ^ 2) * (u * √(1 + u ^ 2) - Real.arsinh u) / u ^ 3

/-- **One curve.** -/
theorem one_curve {x v : ℝ → ℝ} {N E : ℝ} (h : Falls x v N 0 0) (hN : 0 < N) (hE : 0 < E) (kept : ∀ t, 0 < t → energy N 0 (x t) (v t) = E) (hv : ∀ t, 0 < t → 0 < v t)
    (start : Tendsto x (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∃ u, 0 < u ∧ slows N (x t) (v t) = slowingOf u ∧ t * v t / x t = ageOf u := by
  unfold slowingOf ageOf
  set A := N / (6 * E) with hA
  have A0 : 0 < A := by positivity
  have r0 : 0 < √E := Real.sqrt_pos.2 hE
  have rr : √E ^ 2 = E := Real.sq_sqrt hE.le
  set u : ℝ → ℝ := fun t => √(x t / (2 * A)) with hu
  have up (t : ℝ) (ht : 0 < t) : 0 < u t := Real.sqrt_pos.2 (div_pos (h.pos t ht) (by positivity))
  have us (t : ℝ) (ht : 0 < t) : u t ^ 2 = x t / (2 * A) := Real.sq_sqrt (div_pos (h.pos t ht) (by positivity)).le
  have xu (t : ℝ) (ht : 0 < t) : x t = 2 * A * u t ^ 2 := by rw [us t ht]; field_simp
  have q0 (t : ℝ) : 0 < √(1 + u t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have qs (t : ℝ) : √(1 + u t ^ 2) ^ 2 = 1 + u t ^ 2 := Real.sq_sqrt (by positivity)
  -- the speed
  have vu (t : ℝ) (ht : 0 < t) : v t = √E * √(1 + u t ^ 2) / u t := by
    have k := kept t ht
    unfold energy at k
    have e : v t ^ 2 = (√E * √(1 + u t ^ 2) / u t) ^ 2 := by
      have n := (up t ht).ne'
      rw [div_pow, mul_pow, rr, qs]
      have : N / (3 * x t) = E / u t ^ 2 := by rw [xu t ht, hA]; field_simp; ring
      have : v t ^ 2 = E + E / u t ^ 2 := by linarith
      rw [this]; field_simp; ring
    exact (pow_left_inj₀ (hv t ht).le (div_pos (mul_pos r0 (q0 t)) (up t ht)).le two_ne_zero).1 e
  have du (t : ℝ) (ht : 0 < t) : HasDerivAt u (v t / (2 * A) / (2 * u t)) t := ((h.moves t ht).div_const (2 * A)).sqrt (div_pos (h.pos t ht) (by positivity)).ne'
  obtain ⟨c, hc⟩ := const_after (t₀ := 0) (f := fun t => t - A / √E * age (u t)) fun t ht => by
    have := (hasDerivAt_id' t).fun_sub (((age_deriv (u t)).comp t (du t ht)).const_mul (A / √E))
    refine this.congr_deriv ?_
    have n := (up t ht).ne'
    have m := (q0 t).ne'
    rw [vu t ht]; field_simp; ring
  have c0 : c = 0 := by
    have l : Tendsto (fun t => t - A / √E * age (u t)) (𝓝[>] 0) (𝓝 0) := by
      have a : Tendsto u (𝓝[>] 0) (𝓝 0) := by simpa using (start.div_const (2 * A)).sqrt
      have b : Tendsto (fun t => age (u t)) (𝓝[>] 0) (𝓝 0) := by
        have := (age_deriv 0).continuousAt.tendsto.comp a
        simpa [age, Function.comp_def] using this
      have i : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using i.sub (b.const_mul (A / √E))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
    filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs).symm
  have te : t = A / √E * age (u t) := by have := hc t ht; rw [c0] at this; linarith
  have n := (up t ht).ne'
  have m := (q0 t).ne'
  refine ⟨u t, up t ht, ?_, ?_⟩
  · unfold slows Differences.patch
    rw [vu t ht, xu t ht, div_pow, mul_pow (√E), rr, qs]
    have : (1 + u t ^ 2) ≠ 0 := by positivity
    have N6 : N = 6 * E * A := by rw [hA]; field_simp
    rw [N6]; field_simp; ring
  · have : t * v t / x t = A / √E * age (u t) * (√E * √(1 + u t ^ 2) / u t) / (2 * A * u t ^ 2) := by rw [← te, ← vu t ht, ← xu t ht]
    rw [this, age]; field_simp

/-- **A point of the curve**, with `u = sinh x` and `y = e^{2x}`. -/
theorem curve_point {x y : ℝ} (hx : 0 < x) (hy : y = Real.exp (2 * x)) :
    slowingOf (Real.sinh x) = 2 / (y + y⁻¹ + 2) ∧ ageOf (Real.sinh x) = (y - y⁻¹) / 4 * ((y - y⁻¹) / 4 - x) / ((y + y⁻¹ - 2) / 4) ^ 2 := by
  have s : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have c : 0 < Real.cosh x := Real.cosh_pos x
  have k := Real.cosh_sq x
  have r : √(1 + Real.sinh x ^ 2) = Real.cosh x := by rw [add_comm, ← k, Real.sqrt_sq c.le]
  have i : y⁻¹ = Real.exp (-(2 * x)) := by rw [hy, Real.exp_neg]
  have a : (y - y⁻¹) / 4 = Real.sinh x * Real.cosh x := by
    have := Real.sinh_two_mul x
    rw [Real.sinh_eq, ← hy, ← i] at this; linarith
  have b : (y + y⁻¹) / 2 = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    have := Real.cosh_two_mul x
    rw [Real.cosh_eq, ← hy, ← i] at this; exact this
  constructor
  · rw [slowingOf, show y + y⁻¹ + 2 = 4 * (1 + Real.sinh x ^ 2) by linarith]
    field_simp; ring
  · rw [ageOf, r, Real.arsinh_sinh, a, show (y + y⁻¹ - 2) / 4 = Real.sinh x ^ 2 by linarith]
    field_simp

end E8Transitions.LoadCurve
