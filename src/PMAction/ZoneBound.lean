import PMAction.LeadingLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# The D₄ Brillouin-zone lower bound

`LeadingLog` bounds the link-Laplacian symbol inside the ball `a²|k|² ≤ 6`
(`half_le_symbol`). This module covers the rest of the D₄ Brillouin zone, the Voronoi cell of
`2π · D₄*`: `|x_i| ≤ π` and `Σ_i |x_i| ≤ 2π`.

* `root_cos_sum`: `Σ_r (1 − cos(r·x)) = 2(12 + Σ_i cos(x_i)² − (Σ_i cos x_i)²)`.
* `root_sum_s_form`: with `s_i = 1 − cos x_i`, the same sum is
  `4(3Σ_i s_i − Σ_{i<j} s_i s_j)`.
* `zone_lower`: on the zone, `Σ_r (1 − cos(r·x)) ≥ κ |x|²` with `κ = 6/π²`.
* `symbol_zone_lower`: if `a > 0` and `a w` is in the zone, then
  `symbol a w ≥ (κ/6)|w|²`.

The sharp constant is `16/π²`, attained at `(π,π,0,0)`, where the sum is `32` and
`|x|² = 2π²`. The proof here is deliberately coarser: on the zone
`Σ_i (1 − cos x_i) ≤ 6`, from `1 − cos y ≤ 4y/π − 2y²/π²` (Jordan applied to `π − y`)
and Cauchy on `Σ_i |x_i|`; together with `Σ_{i<j} s_i s_j ≤ (3/8)(Σ_i s_i)²` this gives
`Σ_r ≥ 3Σ_i s_i ≥ (6/π²)|x|²`. The sharp `16/π²` and the suggested intermediate `12/π²`
(both requiring a finer use of `Σ_i |x_i| ≤ 2π`) remain open.
-/

noncomputable section
namespace PMAction.ZoneBound
open Real PMAction.D4Gauge PMAction.LeadingLog

/-- The D₄ Brillouin zone, the Voronoi cell of `2π · D₄*`: `|x_i| ≤ π` and `Σ|x_i| ≤ 2π`. -/
def Zone (x : Fin 4 → ℝ) : Prop := (∀ i, |x i| ≤ π) ∧ ∑ i, |x i| ≤ 2 * π

/-- The four roots attached to an unordered pair `(i,j)` and two signs. -/
def pairRoot (ij : Fin 4 × Fin 4) (st : Bool × Bool) : Fin 4 → Fin 3 :=
  fun k => if k = ij.1 then (if st.1 then 0 else 2)
    else if k = ij.2 then (if st.2 then 0 else 2) else 1

/-- The index set of the six unordered pairs, each with four sign choices. -/
def pairIdx : Finset ((Fin 4 × Fin 4) × (Bool × Bool)) :=
  (((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2)) ×ˢ Finset.univ

lemma roots_eq_pairIdx_image :
    roots = pairIdx.image (fun a => pairRoot a.1 a.2) := by
  decide +kernel

lemma pairRoot_inj_on :
    ∀ a ∈ pairIdx, ∀ b ∈ pairIdx, pairRoot a.1 a.2 = pairRoot b.1 b.2 → a = b := by
  decide +kernel

lemma rk_pairRoot (ij : Fin 4 × Fin 4) (st : Bool × Bool) (x : Fin 4 → ℝ)
    (h : ij.1 ≠ ij.2) :
    rk (pairRoot ij st) x =
      (if st.1 then -x ij.1 else x ij.1) + (if st.2 then -x ij.2 else x ij.2) := by
  obtain ⟨i, j⟩ := ij
  unfold rk pairRoot vec
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> cases st.1 <;> cases st.2 <;>
    simp_all [Fin.isValue] <;> ring

lemma sum_pairRoot_cos (i j : Fin 4) (h : i ≠ j) (x : Fin 4 → ℝ) :
    ∑ st : Bool × Bool, cos (rk (pairRoot (i, j) st) x) =
      4 * cos (x i) * cos (x j) := by
  have hsum : ∑ st : Bool × Bool, cos (rk (pairRoot (i, j) st) x) =
      cos (x i + x j) + cos (x i - x j) + cos (-x i + x j) + cos (-x i - x j) := by
    rw [show (Finset.univ : Finset (Bool × Bool)) = Finset.univ ×ˢ Finset.univ by rfl,
      Finset.sum_product]
    simp [rk_pairRoot (i, j) _ x h]
    have hA : cos (-x i + -x j) = cos (x i + x j) := by
      rw [show -x i + -x j = -(x i + x j) by ring, cos_neg]
    have hB : cos (-x i + x j) = cos (x i - x j) := by
      rw [show -x i + x j = -(x i - x j) by ring, cos_neg]
    have hC : cos (x i + -x j) = cos (x i - x j) := by
      rw [show x i + -x j = x i - x j by ring]
    have hR4 : cos (-x i - x j) = cos (x i + x j) := by
      rw [show -x i - x j = -(x i + x j) by ring, cos_neg]
    rw [hA, hB, hC, hR4]
    ring
  rw [hsum]
  have e1 : cos (-x i + x j) = cos (x i - x j) := by
    rw [show -x i + x j = -(x i - x j) by ring, cos_neg]
  have e2 : cos (-x i - x j) = cos (x i + x j) := by
    rw [show -x i - x j = -(x i + x j) by ring, cos_neg]
  rw [e1, e2]
  have e3 : cos (x i + x j) + cos (x i - x j) = 2 * cos (x i) * cos (x j) := by
    rw [cos_add, cos_sub]; ring
  linarith

lemma cos_roots_sum (x : Fin 4 → ℝ) :
    ∑ r ∈ roots, cos (rk r x) =
      4 * ∑ i, ∑ j, if i < j then cos (x i) * cos (x j) else 0 := by
  have hmain : ∑ r ∈ roots, cos (rk r x) =
      ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
        ∑ st : Bool × Bool, cos (rk (pairRoot p st) x) := by
    rw [roots_eq_pairIdx_image,
      Finset.sum_image (fun a ha b hb hab => pairRoot_inj_on a ha b hb hab)]
    rw [pairIdx, Finset.sum_product]
  calc
    ∑ r ∈ roots, cos (rk r x)
        = ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
            ∑ st : Bool × Bool, cos (rk (pairRoot p st) x) := hmain
    _ = ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
          4 * cos (x p.1) * cos (x p.2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
          exact sum_pairRoot_cos p.1 p.2 (ne_of_lt hlt) x
    _ = 4 * ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
          cos (x p.1) * cos (x p.2) := by
          rw [Finset.mul_sum]
          simp only [mul_assoc]
    _ = 4 * ∑ i, ∑ j, if i < j then cos (x i) * cos (x j) else 0 := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]

lemma pair_cos_sum (c : Fin 4 → ℝ) :
    (∑ i, ∑ j, if i < j then c i * c j else 0) =
      ((∑ i, c i) ^ 2 - ∑ i, c i ^ 2) / 2 := by
  simp only [Fin.sum_univ_four]
  norm_num [Fin.isValue]
  ring

/-- **Root cosine sum.** `Σ_r (1 − cos(r·x)) = 2(12 + Σ cos(x_i)² − (Σ cos x_i)²)`. -/
theorem root_cos_sum (x : Fin 4 → ℝ) :
    ∑ r ∈ roots, (1 - cos (rk r x)) =
      2 * (12 + ∑ i, cos (x i) ^ 2 - (∑ i, cos (x i)) ^ 2) := by
  have hc := cos_roots_sum x
  rw [Finset.sum_sub_distrib, Finset.sum_const, roots_card, hc]
  rw [pair_cos_sum (fun i => cos (x i))]
  norm_num
  ring

/-- **The same sum in `s_i = 1 − cos x_i` form.** Each pair `i < j` contributes
`4(1 − cos x_i cos x_j)`, hence `4(3 Σ s_i − Σ_{i<j} s_i s_j)`. -/
theorem root_sum_s_form (x : Fin 4 → ℝ) :
    ∑ r ∈ roots, (1 - cos (rk r x)) =
      4 * (3 * ∑ i, (1 - cos (x i)) -
        ∑ i, ∑ j, if i < j then (1 - cos (x i)) * (1 - cos (x j)) else 0) := by
  rw [root_cos_sum]
  have hshift : (6 - ∑ i, ∑ j, if i < j then cos (x i) * cos (x j) else 0) =
      3 * (∑ i, (1 - cos (x i))) -
        ∑ i, ∑ j, if i < j then (1 - cos (x i)) * (1 - cos (x j)) else 0 := by
    simp only [Fin.sum_univ_four]
    norm_num [Fin.isValue]
    ring
  have hpair := pair_cos_sum (fun i => cos (x i))
  have e : 2 * (12 + ∑ i, cos (x i) ^ 2 - (∑ i, cos (x i)) ^ 2) =
      4 * (6 - ∑ i, ∑ j, if i < j then cos (x i) * cos (x j) else 0) := by
    rw [hpair]
    ring
  rw [e, hshift]

/-! ## The zone bound -/

/-- The positive constant proved here: `6/π²`. It is not the sharp `16/π²`; see the module
docstring. -/
def kappa : ℝ := 6 / π ^ 2

/-- Upper bound complementary to Jordan's inequality: on `[0,π]`,
`1 − cos y ≤ 4y/π − 2y²/π²`. It is Jordan applied to `π − y`. -/
lemma one_sub_cos_le_quad {y : ℝ} (hy0 : 0 ≤ y) (hyp : y ≤ π) :
    1 - cos y ≤ 4 / π * y - 2 / π ^ 2 * y ^ 2 := by
  have hx : |π - y| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [pi_pos]
  have h := Real.cos_le_one_sub_mul_cos_sq (x := π - y) hx
  rw [cos_pi_sub] at h
  have e0 : 2 / π ^ 2 * (π - y) ^ 2 = 2 * (π - y) ^ 2 / π ^ 2 := by ring
  have h' : 1 - cos y ≤ 2 - 2 * (π - y) ^ 2 / π ^ 2 := by linarith [h, e0]
  have e : 2 - 2 * (π - y) ^ 2 / π ^ 2 = 4 / π * y - 2 / π ^ 2 * y ^ 2 := by
    field_simp
    ring
  linarith [h', e]

/-- Jordan's inequality in the form used below: for `|x| ≤ π`,
`2x²/π² ≤ 1 − cos x`. -/
lemma jordan (x : ℝ) (hx : |x| ≤ π) : 2 * x ^ 2 / π ^ 2 ≤ 1 - cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq (x := x) hx
  have e : 2 * x ^ 2 / π ^ 2 = 2 / π ^ 2 * x ^ 2 := by ring
  rw [e]
  linarith

/-- On the zone the sum of the `1 − cos x_i` is at most `6`. The proof uses
`1 − cos y ≤ 4y/π − 2y²/π²` and Cauchy on `Σ|x_i|`. -/
lemma sum_one_sub_cos_le_six {x : Fin 4 → ℝ} (hx : Zone x) :
    ∑ i, (1 - cos (x i)) ≤ 6 := by
  have hp := pi_pos
  have hupper : ∑ i, (1 - cos (x i)) ≤
      ∑ i, (4 / π * |x i| - 2 / π ^ 2 * |x i| ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := one_sub_cos_le_quad (abs_nonneg (x i)) (hx.1 i)
    rwa [cos_abs] at h
  have hsum : ∑ i, (4 / π * |x i| - 2 / π ^ 2 * |x i| ^ 2) =
      4 / π * (∑ i, |x i|) - 2 / π ^ 2 * (∑ i, |x i| ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hQ : ∑ i, |x i| ^ 2 = ∑ i, x i ^ 2 := by
    exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]
  have hY0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hY2 : ∑ i, |x i| ≤ 2 * π := hx.2
  have hcauchy : (∑ i, |x i|) ^ 2 ≤ (4 : ℝ) * (∑ i, |x i| ^ 2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|))
  have hQlow : (∑ i, |x i|) ^ 2 / 4 ≤ ∑ i, |x i| ^ 2 := by nlinarith
  have hmain : 4 / π * (∑ i, |x i|) - 2 / π ^ 2 * (∑ i, |x i| ^ 2) ≤ 6 := by
    have h1 : 4 / π * (∑ i, |x i|) - 2 / π ^ 2 * (∑ i, |x i| ^ 2) ≤
        4 / π * (∑ i, |x i|) - 2 / π ^ 2 * ((∑ i, |x i|) ^ 2 / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hQlow
        (show (0 : ℝ) ≤ 2 / π ^ 2 by positivity)
      linarith [hmul]
    have h2 : 4 / π * (∑ i, |x i|) - 2 / π ^ 2 * ((∑ i, |x i|) ^ 2 / 4) ≤ 6 := by
      set Y := ∑ i, |x i|
      have e : 6 - (4 / π * Y - 2 / π ^ 2 * (Y ^ 2 / 4)) =
          ((2 * π - Y) * (6 * π - Y)) / (2 * π ^ 2) := by
        field_simp
        ring
      have hfac : 0 ≤ (2 * π - Y) * (6 * π - Y) :=
        mul_nonneg (by linarith) (by linarith)
      rw [← sub_nonneg, e]
      positivity
    linarith
  rw [hsum] at hupper
  exact hupper.trans hmain

/-- **The zone lower bound (weaker constant `κ = 6/π²`).** For every `x` in the D₄ Brillouin
zone, `Σ_r (1 − cos(r·x)) ≥ κ |x|²`. The sharp constant is `16/π²`, attained at
`(π,π,0,0)`; the proof here uses the coarser Cauchy bound on `Σ_{i<j} s_i s_j` and gives
`6/π²`. -/
theorem zone_lower {x : Fin 4 → ℝ} (hx : Zone x) :
    kappa * sq4 x ≤ ∑ r ∈ roots, (1 - cos (rk r x)) := by
  set u : ℝ := ∑ i, (1 - cos (x i)) with hu
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)
  have hu6 : u ≤ 6 := sum_one_sub_cos_le_six hx
  have hp := pair_cos_sum (fun i => 1 - cos (x i))
  have hS := root_sum_s_form x
  set P : ℝ := ∑ i, ∑ j, if i < j then (1 - cos (x i)) * (1 - cos (x j)) else 0
  have hP : P = (u ^ 2 - ∑ i, (1 - cos (x i)) ^ 2) / 2 := hp
  have hcs : u ^ 2 ≤ (4 : ℝ) * ∑ i, (1 - cos (x i)) ^ 2 := by
    simpa [u] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => 1 - cos (x i)))
  have hss : u ^ 2 / 4 ≤ ∑ i, (1 - cos (x i)) ^ 2 := by nlinarith
  have hPle : P ≤ 3 / 8 * u ^ 2 := by
    rw [hP]
    nlinarith
  have hS3 : 3 * u ≤ ∑ r ∈ roots, (1 - cos (rk r x)) := by
    rw [hS]
    nlinarith
  have hq : kappa * sq4 x ≤ 3 * u := by
    have hju : 2 * sq4 x / π ^ 2 ≤ u := by
      rw [hu, sq4]
      have e : (∑ i, 2 * x i ^ 2 / π ^ 2) = 2 * (∑ i, x i ^ 2) / π ^ 2 := by
        rw [← Finset.sum_div, Finset.mul_sum]
      rw [← e]
      exact Finset.sum_le_sum fun i _ => jordan (x i) (hx.1 i)
    have hju' : 2 * sq4 x ≤ u * π ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hju
      exact hju
    rw [kappa]
    rw [show 6 / π ^ 2 * sq4 x = 6 * sq4 x / π ^ 2 by ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hju']
  linarith

/-- Scaling of `sq4`: `|a w|² = a² |w|²`. -/
lemma sq4_smul (a : ℝ) (w : Fin 4 → ℝ) : sq4 (fun i => a * w i) = a ^ 2 * sq4 w := by
  unfold sq4
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `rk` commutes with a scalar: `r·(a w) = a (r·w)`. -/
lemma rk_smul (a : ℝ) (r : Fin 4 → Fin 3) (w : Fin 4 → ℝ) :
    rk r (fun i => a * w i) = a * rk r w := by
  unfold rk
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The symbol on the zone.** If `a > 0` and `a w` lies in the D₄ zone, then
`symbol a w ≥ (κ/6)|w|²`, with `κ = 6/π²`. -/
theorem symbol_zone_lower {a : ℝ} (ha : 0 < a) {w : Fin 4 → ℝ}
    (hw : Zone (fun i => a * w i)) :
    kappa / 6 * sq4 w ≤ symbol a w := by
  have h := zone_lower hw
  have hsc : sq4 (fun i => a * w i) = a ^ 2 * sq4 w := sq4_smul a w
  rw [hsc] at h
  unfold symbol
  rw [le_div_iff₀ (by positivity)]
  have hleft : kappa / 6 * sq4 w * (6 * a ^ 2) = kappa * (a ^ 2 * sq4 w) := by ring
  rw [hleft]
  simpa [rk_smul] using h

end PMAction.ZoneBound
