import E8Transitions.SilentLight

/-!
# Round waves of light on the silent links

A long wave of light with momentum `k` and direction `p` puts `p·r` on each
link `r`.  On the four triangles `a = b + c` (`SilentLight.triangle`), taken
in the two orientations `(b,c)` and `(c,b)`, the midpoint flux is

`(p·x)e^{i k·x/2} + (p·y)e^{i k·(x + y/2)} - (p·(x+y))e^{i k·(x+y)/2}`.

* `midFlux_eq_lead_add_error`: expanding the exponentials derives the leading
  flux `± (i/2) (k × p)·(x × y)` and bounds the remainder by `64 |k|² |p|`
  for `|k| ≤ 1` and the six roots.
* `sum_lead_sq`: the sum of squared leading fluxes over the four triangles
  taken twice is `2 |k × p|²`.
* `sum_link_sq`: the sum of `(p·r)²` over the six links is `4 |p|²`.
* `flux_ratio`: for `p ⟂ k` and `p ≠ 0`, the ratio is `|k|²/2` in every
  direction.
* `no_mixing`: the leading flux has opposite signs on the two orientations,
  and the flux of any link phases at rest has the same sign. So the two do
  not overlap, and the three waves that do not go to rest leave the ratio as
  it is to this order.

**So long waves of light have one speed in all directions, for both
polarizations.** The square of the rate is `64 · |k|²/2 = 32 |k|²`, as along
an axis (`OpenRoom.light_square`) and as for matter with no mass. That the
exact eigenvalue goes to this ratio, with a bound for the rest, is not
written out.
-/

noncomputable section
namespace E8Transitions.RoundLight
open SilentLight

abbrev V3 := Fin 3 → ℝ

/-- The six silent-root link vectors, as real vectors. -/
def root (a : Fin 6) : V3 := fun j => (six a j : ℝ)

def dot (u v : V3) : ℝ := ∑ j, u j * v j

def cross (u v : V3) : V3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

def normSq (u : V3) : ℝ := dot u u

def norm (u : V3) : ℝ := Real.sqrt (normSq u)

lemma normSq_nonneg (u : V3) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)

lemma normSq_eq_zero_iff (u : V3) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    unfold normSq dot at h
    have hnon : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u i * u i :=
      fun i _ => mul_self_nonneg (u i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp h j (Finset.mem_univ j)
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (u j)]
  · rintro rfl
    simp [normSq, dot]

lemma dot_sq_le (u v : V3) : (dot u v) ^ 2 ≤ normSq u * normSq v := by
  have h : (dot u v) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 +
      (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 = normSq u * normSq v := by
    simp [dot, normSq, Fin.sum_univ_three]; ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

lemma abs_dot_le (u v : V3) : |dot u v| ≤ norm u * norm v := by
  have h := dot_sq_le u v
  rw [← Real.sqrt_sq_eq_abs, norm, norm, ← Real.sqrt_mul (normSq_nonneg u)]
  exact Real.sqrt_le_sqrt h

lemma root_normSq (a : Fin 6) : normSq (root a) = 2 := by
  fin_cases a <;> simp [normSq, dot, root, six, Fin.sum_univ_three] <;> norm_num

lemma root_norm_le_two (a : Fin 6) : norm (root a) ≤ 2 := by
  unfold norm
  rw [root_normSq]
  norm_num

lemma cross_dot (k p x y : V3) :
    dot (cross k p) (cross x y) = dot k x * dot p y - dot k y * dot p x := by
  simp [dot, cross, Fin.sum_univ_three]; ring

lemma normSq_cross (u v : V3) :
    normSq (cross u v) = normSq u * normSq v - (dot u v) ^ 2 := by
  simp [normSq, cross, dot, Fin.sum_univ_three]; ring

/-- Error of one exponential linearization, bounded for `|t| ≤ 3`. -/
def linErr (t : ℝ) : ℂ :=
  Complex.exp (((t : ℝ) : ℂ) * Complex.I) - 1 - ((t : ℝ) : ℂ) * Complex.I

lemma linErr_eq (t : ℝ) :
    linErr t = ((Real.cos t - 1 : ℝ) : ℂ) + (((Real.sin t - t : ℝ) : ℂ) * Complex.I) := by
  unfold linErr
  rw [Complex.exp_mul_I]
  push_cast
  ring

lemma linErr_norm_le (t : ℝ) (ht : |t| ≤ 3) : ‖linErr t‖ ≤ t ^ 2 := by
  rw [linErr_eq]
  have h1 : ‖((Real.cos t - 1 : ℝ) : ℂ) + (((Real.sin t - t : ℝ) : ℂ) * Complex.I)‖ ≤
      |Real.cos t - 1| + |Real.sin t - t| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hc : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 := Real.cos_le_one t
    rw [abs_le]; constructor <;> linarith
  have hs : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact Real.abs_sub_sin_le t
  have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have hs2 : |Real.sin t - t| ≤ t ^ 2 / 2 := by
    have hf : |t| ^ 3 / 6 = (|t| / 6) * t ^ 2 := by
      rw [show |t| ^ 3 = |t| * |t| ^ 2 by ring, ht2]; ring
    rw [hf] at hs
    have : |t| / 6 ≤ 1 / 2 := by linarith [abs_nonneg t]
    nlinarith [sq_nonneg t]
  linarith

/-- The leading flux `± (i/2) (k × p)·(x × y)`. -/
def leadFlux (k p x y : V3) : ℂ :=
  Complex.I * (((dot (cross k p) (cross x y)) / 2 : ℝ) : ℂ)

/-- Exact midpoint flux for the oriented triangle `(x,y)`. -/
def midFlux (k p x y : V3) : ℂ :=
  ((dot p x : ℝ) : ℂ) * Complex.exp (((dot k x / 2 : ℝ) : ℂ) * Complex.I) +
    ((dot p y : ℝ) : ℂ) *
      Complex.exp ((((dot k x + dot k y / 2 : ℝ) : ℂ)) * Complex.I) -
    ((dot p (x + y) : ℝ) : ℂ) *
      Complex.exp ((((dot k (x + y) / 2 : ℝ) : ℂ)) * Complex.I)

/-- **Expansion derives the leading flux.** -/
theorem midFlux_eq_lead_add_error (k p x y : V3) :
    midFlux k p x y - leadFlux k p x y =
      ((dot p x : ℝ) : ℂ) * linErr (dot k x / 2) +
      ((dot p y : ℝ) : ℂ) * linErr (dot k x + dot k y / 2) -
      ((dot p (x + y) : ℝ) : ℂ) * linErr (dot k (x + y) / 2) := by
  have hpxy : dot p (x + y) = dot p x + dot p y := by
    simp [dot, mul_add, Finset.sum_add_distrib]
  have hkxy : dot k (x + y) = dot k x + dot k y := by
    simp [dot, mul_add, Finset.sum_add_distrib]
  have ea : Complex.exp (((dot k x / 2 : ℝ) : ℂ) * Complex.I) =
      1 + ((dot k x / 2 : ℝ) : ℂ) * Complex.I + linErr (dot k x / 2) := by
    unfold linErr; ring
  have eb : Complex.exp ((((dot k x + dot k y / 2 : ℝ) : ℂ)) * Complex.I) =
      1 + ((dot k x + dot k y / 2 : ℝ) : ℂ) * Complex.I +
        linErr (dot k x + dot k y / 2) := by
    unfold linErr; ring
  have ec : Complex.exp ((((dot k (x + y) / 2 : ℝ) : ℂ)) * Complex.I) =
      1 + ((dot k (x + y) / 2 : ℝ) : ℂ) * Complex.I +
        linErr (dot k (x + y) / 2) := by
    unfold linErr; ring
  unfold midFlux leadFlux
  rw [hpxy, ea, eb, ec, cross_dot, hkxy]
  push_cast
  ring

/-- **The midpoint flux is the leading flux plus a second-order error.** -/
theorem root_midFlux_error (k p : V3) (b c : Fin 6)
    (hk : normSq k ≤ 1) :
    ‖midFlux k p (root b) (root c) - leadFlux k p (root b) (root c)‖ ≤
      64 * normSq k * norm p := by
  let x := root b
  let y := root c
  let Px := dot p x
  let Py := dot p y
  let Pxy := dot p (x + y)
  let t1 := dot k x / 2
  let t2 := dot k x + dot k y / 2
  let t3 := dot k (x + y) / 2
  have hpxy : Pxy = Px + Py := by
    simp [Pxy, Px, Py, dot, mul_add, Finset.sum_add_distrib]
  have hx : norm x ≤ 2 := root_norm_le_two b
  have hy : norm y ≤ 2 := root_norm_le_two c
  have hk0 : 0 ≤ normSq k := normSq_nonneg k
  have hp0 : 0 ≤ norm p := Real.sqrt_nonneg _
  have hk1 : norm k ≤ 1 := by
    unfold norm
    rw [Real.sqrt_le_one]
    exact hk
  have hksq : norm k ^ 2 = normSq k := by
    unfold norm; rw [Real.sq_sqrt (normSq_nonneg k)]
  have hpx : |Px| ≤ 2 * norm p := by
    calc |Px| ≤ norm p * norm x := abs_dot_le p x
      _ ≤ norm p * 2 := mul_le_mul_of_nonneg_left hx hp0
      _ = 2 * norm p := by ring
  have hpy : |Py| ≤ 2 * norm p := by
    calc |Py| ≤ norm p * norm y := abs_dot_le p y
      _ ≤ norm p * 2 := mul_le_mul_of_nonneg_left hy hp0
      _ = 2 * norm p := by ring
  have hpxy' : |Pxy| ≤ 4 * norm p := by
    rw [hpxy]
    calc |Px + Py| ≤ |Px| + |Py| := abs_add_le _ _
      _ ≤ 2 * norm p + 2 * norm p := add_le_add hpx hpy
      _ = 4 * norm p := by ring
  have hdotx : |dot k x| ≤ 2 := by
    calc |dot k x| ≤ norm k * norm x := abs_dot_le k x
      _ ≤ 1 * 2 := mul_le_mul hk1 hx (Real.sqrt_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hdoty : |dot k y| ≤ 2 := by
    calc |dot k y| ≤ norm k * norm y := abs_dot_le k y
      _ ≤ 1 * 2 := mul_le_mul hk1 hy (Real.sqrt_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have ht1 : |t1| ≤ 3 := by
    have : |t1| ≤ 1 := by
      unfold t1
      rw [abs_div, abs_two]
      nlinarith [abs_nonneg (dot k x)]
    linarith
  have ht2 : |t2| ≤ 3 := by
    unfold t2
    have := abs_add_le (dot k x) (dot k y / 2)
    have hy2 : |dot k y / 2| ≤ 1 := by
      rw [abs_div, abs_two]; linarith
    nlinarith [abs_nonneg (dot k x)]
  have ht3 : |t3| ≤ 3 := by
    unfold t3
    have hsum : |dot k (x + y)| ≤ |dot k x| + |dot k y| := by
      have e : dot k (x + y) = dot k x + dot k y := by
        simp [dot, mul_add, Finset.sum_add_distrib]
      rw [e]; exact abs_add_le _ _
    rw [abs_div, abs_two]
    linarith
  have hdotxle : |dot k x| ≤ 2 * norm k := by
    calc |dot k x| ≤ norm k * norm x := abs_dot_le k x
      _ ≤ norm k * 2 := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
      _ = 2 * norm k := by ring
  have hdotyle : |dot k y| ≤ 2 * norm k := by
    calc |dot k y| ≤ norm k * norm y := abs_dot_le k y
      _ ≤ norm k * 2 := mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)
      _ = 2 * norm k := by ring
  have ht1s : t1 ^ 2 ≤ normSq k := by
    have hle : |t1| ≤ norm k := by
      unfold t1
      rw [abs_div, abs_two]
      linarith
    rw [← sq_abs t1, ← hksq]
    exact pow_le_pow_left₀ (abs_nonneg t1) hle 2
  have ht2s : t2 ^ 2 ≤ 9 * normSq k := by
    have hle : |t2| ≤ 3 * norm k := by
      unfold t2
      have h4 : |dot k x + dot k y / 2| ≤ |dot k x| + |dot k y / 2| := abs_add_le _ _
      have h3 : |dot k y / 2| ≤ norm k := by
        rw [abs_div, abs_two]; linarith
      linarith
    rw [← sq_abs t2, ← hksq]
    have := pow_le_pow_left₀ (abs_nonneg t2) hle 2
    nlinarith
  have ht3s : t3 ^ 2 ≤ 4 * normSq k := by
    have hle : |t3| ≤ 2 * norm k := by
      unfold t3
      have e : dot k (x + y) = dot k x + dot k y := by
        simp [dot, mul_add, Finset.sum_add_distrib]
      have hsum : |dot k (x + y)| ≤ |dot k x| + |dot k y| := by
        rw [e]; exact abs_add_le _ _
      rw [abs_div, abs_two]
      linarith
    rw [← sq_abs t3, ← hksq]
    have := pow_le_pow_left₀ (abs_nonneg t3) hle 2
    nlinarith
  have hrem :
      ‖((Px : ℝ) : ℂ) * linErr t1 + ((Py : ℝ) : ℂ) * linErr t2 -
          ((Pxy : ℝ) : ℂ) * linErr t3‖ ≤
        |Px| * t1 ^ 2 + |Py| * t2 ^ 2 + |Pxy| * t3 ^ 2 := by
    have hn1 : ‖((Px : ℝ) : ℂ) * linErr t1‖ ≤ |Px| * t1 ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (linErr_norm_le t1 ht1) (abs_nonneg Px)
    have hn2 : ‖((Py : ℝ) : ℂ) * linErr t2‖ ≤ |Py| * t2 ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (linErr_norm_le t2 ht2) (abs_nonneg Py)
    have hn3 : ‖((Pxy : ℝ) : ℂ) * linErr t3‖ ≤ |Pxy| * t3 ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (linErr_norm_le t3 ht3) (abs_nonneg Pxy)
    refine (norm_sub_le (a := ((Px : ℝ) : ℂ) * linErr t1 + ((Py : ℝ) : ℂ) * linErr t2)
      (b := ((Pxy : ℝ) : ℂ) * linErr t3)).trans ?_
    exact add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hn3
  have hmid : midFlux k p x y - leadFlux k p x y =
      ((Px : ℝ) : ℂ) * linErr t1 + ((Py : ℝ) : ℂ) * linErr t2 -
        ((Pxy : ℝ) : ℂ) * linErr t3 := by
    have := midFlux_eq_lead_add_error k p x y
    simpa [Px, Py, Pxy, t1, t2, t3] using this
  rw [hmid]
  refine hrem.trans ?_
  have h1 : |Px| * t1 ^ 2 ≤ (2 * norm p) * normSq k :=
    mul_le_mul hpx ht1s (sq_nonneg t1) (by positivity)
  have h2 : |Py| * t2 ^ 2 ≤ (2 * norm p) * (9 * normSq k) :=
    mul_le_mul hpy ht2s (sq_nonneg t2) (by positivity)
  have h3 : |Pxy| * t3 ^ 2 ≤ (4 * norm p) * (4 * normSq k) :=
    mul_le_mul hpxy' ht3s (sq_nonneg t3) (by positivity)
  calc |Px| * t1 ^ 2 + |Py| * t2 ^ 2 + |Pxy| * t3 ^ 2
      ≤ (2 * norm p) * normSq k + (2 * norm p) * (9 * normSq k) +
          (4 * norm p) * (4 * normSq k) := add_le_add (add_le_add h1 h2) h3
    _ = 36 * normSq k * norm p := by ring
    _ ≤ 64 * normSq k * norm p := by nlinarith [mul_nonneg hk0 hp0]

/-- The two orientations `(b,c)` and `(c,b)` for each of the four triangles. -/
def oriented (t : Fin 4 × Bool) : V3 × V3 :=
  let q := triangle t.1
  if t.2 then (root q.2.1, root q.2.2) else (root q.2.2, root q.2.1)

/-- **Both orientations of all four triangles have the leading flux plus a
second-order error.** -/
theorem oriented_midFlux_error (k p : V3) (t : Fin 4 × Bool) (hk : normSq k ≤ 1) :
    ‖midFlux k p (oriented t).1 (oriented t).2 -
        leadFlux k p (oriented t).1 (oriented t).2‖ ≤ 64 * normSq k * norm p := by
  rcases t with ⟨i, b⟩
  cases b
  · simpa [oriented] using root_midFlux_error k p (triangle i).2.2 (triangle i).2.1 hk
  · simpa [oriented] using root_midFlux_error k p (triangle i).2.1 (triangle i).2.2 hk

lemma leadFlux_swap (k p x y : V3) : leadFlux k p y x = - leadFlux k p x y := by
  have h : dot (cross k p) (cross y x) = - dot (cross k p) (cross x y) := by
    simp [dot, cross, Fin.sum_univ_three]; ring
  unfold leadFlux
  rw [h]
  push_cast
  ring

lemma norm_leadFlux_sq (k p x y : V3) :
    ‖leadFlux k p x y‖ ^ 2 =
      (1 / 4 : ℝ) * (dot (cross k p) (cross x y)) ^ 2 := by
  unfold leadFlux
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [sq_abs]
  ring

/-- **The sum of squared leading fluxes over the four triangles taken twice is
`2 |k × p|²`.** -/
theorem sum_lead_sq (k p : V3) :
    (∑ t : Fin 4 × Bool, ‖leadFlux k p (oriented t).1 (oriented t).2‖ ^ 2) =
      2 * normSq (cross k p) := by
  have htri : (∑ t : Fin 4,
      (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2) =
      4 * normSq (cross k p) := by
    simp [triangle, root, six, dot, cross, normSq, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have h1 : ∀ t : Fin 4, ‖leadFlux k p (root (triangle t).2.1) (root (triangle t).2.2)‖ ^ 2 =
      (1 / 4 : ℝ) * (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2 :=
    fun t => norm_leadFlux_sq _ _ _ _
  have h2 : ∀ t : Fin 4, ‖leadFlux k p (root (triangle t).2.2) (root (triangle t).2.1)‖ ^ 2 =
      (1 / 4 : ℝ) * (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2 := by
    intro t
    rw [leadFlux_swap]
    simp only [norm_neg, norm_leadFlux_sq]
  have hsum : (∑ t : Fin 4 × Bool,
        ‖leadFlux k p (oriented t).1 (oriented t).2‖ ^ 2) =
      ∑ t : Fin 4,
        (‖leadFlux k p (root (triangle t).2.2) (root (triangle t).2.1)‖ ^ 2 +
         ‖leadFlux k p (root (triangle t).2.1) (root (triangle t).2.2)‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    simp only [oriented, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsum]
  simp_rw [h2, h1]
  calc (∑ t : Fin 4,
        ((1 / 4 : ℝ) * (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2 +
         (1 / 4 : ℝ) * (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2))
      = (1 / 2 : ℝ) * ∑ t : Fin 4,
          (dot (cross k p) (cross (root (triangle t).2.1) (root (triangle t).2.2))) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = 2 * normSq (cross k p) := by rw [htri]; ring

/-- **The sum of `(p·r)²` over the six links is `4 |p|²`.** -/
theorem sum_link_sq (p : V3) :
    (∑ a : Fin 6, (dot p (root a)) ^ 2) = 4 * normSq p := by
  simp [root, six, dot, normSq, Fin.sum_univ_six, Fin.sum_univ_three]
  ring

/-- **The flux-to-link ratio for a perpendicular direction.** For `p ⟂ k` and
`p ≠ 0`, the ratio of the summed squared leading fluxes to the summed squared
link amplitudes is `|k|² / 2` in every direction. -/
theorem flux_ratio (k p : V3) (hperp : dot k p = 0) (hp : p ≠ 0) :
    (∑ t : Fin 4 × Bool, ‖leadFlux k p (oriented t).1 (oriented t).2‖ ^ 2) /
      (∑ a : Fin 6, (dot p (root a)) ^ 2) = normSq k / 2 := by
  rw [sum_lead_sq, sum_link_sq]
  have hp0 : normSq p ≠ 0 := fun h => hp ((normSq_eq_zero_iff p).mp h)
  have hpc : normSq (cross k p) = normSq k * normSq p := by
    rw [normSq_cross, hperp]
    ring
  rw [hpc]
  field_simp [hp0]
  ring

/-- **The other link phases do not mix in to this order.** Any phases `h` on the six links have at rest one
flux for both orientations of a triangle, and the leading flux of a long wave has opposite ones. -/
theorem no_mixing (k p : V3) (h : Fin 6 → ℂ) :
    ∑ t : Fin 4 × Bool, leadFlux k p (oriented t).1 (oriented t).2 *
      (h (triangle t.1).2.1 + h (triangle t.1).2.2 - h (triangle t.1).1) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [oriented, ↓reduceIte, Bool.false_eq_true]
  rw [leadFlux_swap k p (root (triangle t).2.1)]
  ring

end E8Transitions.RoundLight
