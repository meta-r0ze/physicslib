import E8Transitions.OneLaw
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# What the growth says without knowing the load

**Nothing fixes the load.** `any_load`: for each number `m` there is a world of `m` nodes that obeys the three requirements of PM, and `m` is kept for ever. So the amount is a part of the start, as is the relative step (`Still.lasting_iff`). It is not a number that is left to derive from the rule.

**But the load drops out.** Things start at one place and part, and they pull each other as the inverse square (`OneLaw`). There are two numbers without a unit: the rate times the age, and the slowing. Both depend on the load, on what is left of the steps, and on the time.
* `one_curve`: they depend on them only by one number `u`. So **there is one curve, with no free number**: the slowing is `slowingOf u = 1 / (2 (1 + u²))`, and the rate times the age is `ageOf u = √(1 + u²) (u √(1 + u²) − arsinh u) / u³`.
* `curve_point`: with `y = e^{2x}` a point of it is a fraction of `y` and `x`. For `y = 2ⁿ` only `log 2` is needed. `e8p --growth` prints these points beside the measured numbers.

* `curve_falls`: more load gives more slowing and less age. So a slowing belongs to one age, and a value between two points has its partner between theirs.

| Slowing | 0 | 0.05 | 0.15 | 0.25 | 1/2 |
| --- | --- | --- | --- | --- | --- |
| Rate times age | 1 | 0.898 | 0.808 | 0.754 | 2/3 |

**The shape of space is a third number.** `curved_share`: the part of the growth law `3H² = ρ + 3E/x²` that is not load is `E/v²`, and this is one less twice the slowing. With own clocks it shows as slices that are curved (`TwoAccounts.own_clocks`), and it is read as the share of curvature.
* `curved_range`: it is between `0` and `1`. `flat_iff`: space is flat exactly if the slowing is `1/2`.
* `flat_age`: **a flat sky has the rate times the age `2/3`.** So on E8 a sky can not be flat and also old.

**So the growth on E8 has a test that needs no amount of matter:** the measured numbers must lie on this curve. A slowing below zero is not on it.

**Premises:** those of `OneLaw`: the pull of the static field, no `Λ` (`Horizon.no_even_push`; the mean of a closed lattice is left out, and it never pushes), and one place at the start. That `E` shows as curvature is proved with no load, and is the reading of `OneLaw` with one.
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

/-- **The share that is not load.** The left side is `3E/x²` over `3H²`. -/
theorem curved_share {N x v : ℝ} (hx : x ≠ 0) (hv : v ≠ 0) : 3 * energy N 0 x v / x ^ 2 / (3 * (v / x) ^ 2) = 1 - 2 * slows N x v := by
  unfold energy slows Differences.patch; field_simp; ring

theorem curved_range {N x v : ℝ} (hx : 0 < x) (hv : 0 < v) (hN : 0 ≤ N) (hE : 0 ≤ energy N 0 x v) : 0 ≤ 1 - 2 * slows N x v ∧ 1 - 2 * slows N x v ≤ 1 := by
  have := slowing_between hx hv hN hE
  constructor <;> linarith [this.1, this.2]

/-- **Flat is the slowing `1/2`.** -/
theorem flat_iff {N x v : ℝ} (hx : 0 < x) (hv : 0 < v) : energy N 0 x v = 0 ↔ slows N x v = 1 / 2 := by
  have e := curved_share (N := N) hx.ne' hv.ne'
  constructor <;> intro h
  · rw [h] at e; simp at e; linarith
  · rw [h] at e
    have z : 3 * energy N 0 x v / x ^ 2 / (3 * (v / x) ^ 2) = 0 := by rw [e]; norm_num
    have p : 3 * (v / x) ^ 2 ≠ 0 := by positivity
    simpa [p, hx.ne'] using z

/-- **A flat sky has the rate times the age `2/3`.** -/
theorem flat_age {x v : ℝ → ℝ} {N : ℝ} (h : Falls x v N 0 0) (hv : ∀ t, 0 < t → 0 < v t) (flat : ∀ t, 0 < t → energy N 0 (x t) (v t) = 0)
    (start : Tendsto (fun t => x t / v t) (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : t * v t / x t = 2 / 3 := by
  obtain ⟨c, hc⟩ := const_after (t₀ := 0) (f := fun t => x t / v t - 3 / 2 * t) fun t ht => by
    have p := (hv t ht).ne'
    refine (((h.moves t ht).fun_div (h.pulled t ht) p).fun_sub ((hasDerivAt_id' t).const_mul (3 / 2))).congr_deriv ?_
    have q := (flat_iff (h.pos t ht) (hv t ht)).1 (flat t ht)
    have e : (v t * v t - x t * Differences.patch 0 N (x t)) / v t ^ 2 = 1 + slows N (x t) (v t) := by unfold slows; field_simp; ring
    rw [e, q]; norm_num
  have c0 : c = 0 := by
    have i : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have l : Tendsto (fun t => x t / v t - 3 / 2 * t) (𝓝[>] 0) (𝓝 0) := by simpa using start.sub (i.const_mul (3 / 2))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
    filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs).symm
  have k := hc t ht
  have a := (h.pos t ht).ne'
  have b := (hv t ht).ne'
  rw [c0] at k
  have : x t = 3 / 2 * t * v t := by field_simp at k; linarith
  rw [this]; field_simp

theorem cusa {x : ℝ} (hx : 0 < x) : 3 * Real.sinh x * Real.cosh x < x * (2 * Real.cosh x ^ 2 + 1) := by
  have up (f f' : ℝ → ℝ) (h0 : f 0 = 0) (d : ∀ t, HasDerivAt f (f' t) t) (p : ∀ t, 0 < t → 0 < f' t) {t : ℝ} (ht : 0 < t) : 0 < f t := by
    have m : StrictMonoOn f (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt) fun t ht => by
      rw [interior_Ici] at ht; rw [(d t).deriv]; exact p t ht
    have := m Set.self_mem_Ici ht.le ht
    rwa [h0] at this
  have c := Real.hasDerivAt_cosh
  have s := Real.hasDerivAt_sinh
  have g1 (t : ℝ) (ht : 0 < t) : 0 < t * Real.cosh t - Real.sinh t :=
    up (fun t => t * Real.cosh t - Real.sinh t) (fun t => t * Real.sinh t) (by simp) (fun t => (((hasDerivAt_id' t).fun_mul (c t)).fun_sub (s t)).congr_deriv (by ring)) (fun t ht => mul_pos ht (Real.sinh_pos_iff.2 ht)) ht
  have g2 (t : ℝ) (ht : 0 < t) : 0 < 2 - 2 * Real.cosh t + t * Real.sinh t :=
    up (fun t => 2 - 2 * Real.cosh t + t * Real.sinh t) (fun t => t * Real.cosh t - Real.sinh t) (by simp) (fun t => ((((c t).const_mul 2).const_sub 2).fun_add ((hasDerivAt_id' t).fun_mul (s t))).congr_deriv (by ring)) g1 ht
  have g3 := up (fun t => t * (2 + Real.cosh t) - 3 * Real.sinh t) (fun t => 2 - 2 * Real.cosh t + t * Real.sinh t) (by simp)
    (fun t => (((hasDerivAt_id' t).fun_mul ((c t).const_add 2)).fun_sub ((s t).const_mul 3)).congr_deriv (by ring)) g2 (by linarith : 0 < 2 * x)
  rw [Real.cosh_two_mul, Real.sinh_two_mul] at g3
  have k := Real.cosh_sq x
  nlinarith

/-- **The curve falls.** -/
theorem curve_falls {u w : ℝ} (hu : 0 < u) (h : u < w) : slowingOf w < slowingOf u ∧ ageOf u < ageOf w := by
  constructor
  · unfold slowingOf
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · have f (x : ℝ) (hx : 0 < x) : ageOf (Real.sinh x) = Real.cosh x * (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 3 := by
      rw [ageOf, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos x).le, Real.arsinh_sinh]
    have d (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => Real.cosh x * (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 3) ((x * (2 * Real.cosh x ^ 2 + 1) - 3 * Real.sinh x * Real.cosh x) / Real.sinh x ^ 4) x := by
      have s := (Real.sinh_pos_iff.2 hx).ne'
      have a := (((Real.hasDerivAt_cosh x).fun_mul (((Real.hasDerivAt_sinh x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (hasDerivAt_id' x))).fun_div ((Real.hasDerivAt_sinh x).fun_pow 3) (pow_ne_zero 3 s))
      refine a.congr_deriv ?_
      have k : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := Real.cosh_sq x
      field_simp
      push_cast
      have k3 : Real.cosh x ^ 3 = Real.cosh x * (Real.sinh x ^ 2 + 1) := by rw [← k]; ring
      ring_nf
      simp only [k3, k]
      ring
    have m : StrictMonoOn (fun x => Real.cosh x * (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 3) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (d x hx).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ioi] at hx
      rw [(d x hx).deriv]
      exact div_pos (sub_pos.2 (cusa hx)) (pow_pos (Real.sinh_pos_iff.2 hx) 4)
    have pu := Real.arsinh_pos_iff.2 hu
    have pw := Real.arsinh_pos_iff.2 (hu.trans h)
    have := m pu pw (Real.arsinh_lt_arsinh.2 h)
    simp only at this
    rwa [← f _ pu, ← f _ pw, Real.sinh_arsinh, Real.sinh_arsinh] at this

end E8Transitions.LoadCurve
