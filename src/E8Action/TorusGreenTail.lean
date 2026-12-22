import E8Action.CubicGreenTail
import E8Action.DipoleProbe
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodic mean-zero Green function tail on the cubic torus

This module constructs the periodic heat kernel on a cubic torus of side `L` by periodizing
the one-dimensional lattice heat kernel `heat1` along each coordinate. Its time integral with
the constant spatial mode removed is `torusGreen`. The main theorem
`torusGreen_sub_cubicGreen_bound` proves the mean-zero periodic correction bound
`|torusGreen L x - cubicGreen x| ≤ C / L` for points with `|x_i| ≤ L/4` and `L ≥ 4`.
Consequently `torus_green_axis_tail` transfers the infinite-lattice tail
`axis_green_tail` to the torus along the axis at `L = n²` via `bulk_tail`.

The cubic substrate geometry and unit spacing remain hypotheses; no measured constants are
used.
-/

noncomputable section
open Real Complex MeasureTheory Filter Topology
open scoped Real Topology

namespace E8Action.CoulombKernel



instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

lemma heat1_neg (t : ℝ) (z : ℤ) : heat1 t (-z) = heat1 t z := by
  unfold heat1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [Int.cast_neg, neg_mul, Real.cos_neg]

lemma heat1_abs_le_gauss_z (t : ℝ) (ht : 0 < t) (z : ℤ)
    (hz : |(z : ℝ)| ≤ 4 * t) :
    |heat1 t z| ≤ Real.exp (-((z : ℝ) ^ 2) / (8 * t)) / Real.sqrt t := by
  by_cases hz0 : 0 ≤ z
  · have h : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz0
    have hzR : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), h]
    have hzabs : |(z : ℝ)| = (z : ℝ) := abs_of_nonneg (by exact_mod_cast hz0)
    have hbound := heat1_gauss_bound t ht z.natAbs (by simpa [hzabs, hzR] using hz)
    rw [h] at hbound
    rw [hzR] at hbound
    simpa using hbound
  · have hzneg : z < 0 := lt_of_not_ge hz0
    have h : (((-z).natAbs : ℕ) : ℤ) = -z := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hzneg))
    have hzR : ((-z).natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), h]
      simp
    have hzabs : |(z : ℝ)| = -(z : ℝ) := abs_of_neg (by exact_mod_cast hzneg)
    have hbound := heat1_gauss_bound t ht ((-z).natAbs) (by
      rw [hzR]; linarith [hz, hzabs])
    rw [h, heat1_neg t z] at hbound
    rw [hzR] at hbound
    rw [show (-(z : ℝ)) ^ 2 = (z : ℝ) ^ 2 by ring] at hbound
    simpa [Int.cast_natCast] using hbound

lemma heat1_small_t_bound_abs (t : ℝ) (ht : 0 < t) (z : ℤ)
    (hz : t < |(z : ℝ)| / 4) :
    |heat1 t z| ≤ Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by
  by_cases hz0 : 0 ≤ z
  · have h : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz0
    have hzR : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), h]
    have hzabs : |(z : ℝ)| = (z : ℝ) := abs_of_nonneg (by exact_mod_cast hz0)
    have h' : t < (z.natAbs : ℝ) / 4 := by simpa [hzabs, hzR] using hz
    have hbound := heat1_small_t_bound ht z.natAbs h'
    rw [h] at hbound
    rw [hzR] at hbound
    simpa [hzabs] using hbound
  · have hzneg : z < 0 := lt_of_not_ge hz0
    have h : (((-z).natAbs : ℕ) : ℤ) = -z := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hzneg))
    have hzR : ((-z).natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), h]
      simp
    have hzabs : |(z : ℝ)| = -(z : ℝ) := abs_of_neg (by exact_mod_cast hzneg)
    have h' : t < ((-z).natAbs : ℝ) / 4 := by simpa [hzabs, hzR] using hz
    have hbound := heat1_small_t_bound ht ((-z).natAbs) h'
    rw [h, heat1_neg t z] at hbound
    rw [hzR] at hbound
    rw [hzabs]
    simpa using hbound

lemma heat1_universal_bound (t : ℝ) (ht : 0 < t) (z : ℤ) :
    |heat1 t z| ≤ Real.exp (-((z : ℝ) ^ 2) / (8 * t)) / Real.sqrt t +
      Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by
  by_cases hz : |(z : ℝ)| ≤ 4 * t
  · exact (heat1_abs_le_gauss_z t ht z hz).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hz' : t < |(z : ℝ)| / 4 := by linarith
    exact (heat1_small_t_bound_abs t ht z hz').trans
      (le_add_of_nonneg_left (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))

lemma heat1_abs_le_one_add_inv_sqrt (t : ℝ) (ht : 0 < t) (z : ℤ) :
    |heat1 t z| ≤ 1 + 1 / Real.sqrt t := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hinv : 0 < 1 / Real.sqrt t := by positivity
  by_cases hz : |(z : ℝ)| ≤ 4 * t
  · have h := heat1_abs_le_gauss_z t ht z hz
    have hsquare : 0 ≤ (z : ℝ) ^ 2 := sq_nonneg _
    have hpos : 0 ≤ 8 * t := by positivity
    have hneg : -((z : ℝ) ^ 2) / (8 * t) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsquare) hpos
    have hexp : Real.exp (-((z : ℝ) ^ 2) / (8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
    have h2 : Real.exp (-((z : ℝ) ^ 2) / (8 * t)) / Real.sqrt t ≤ 1 / Real.sqrt t := by
      exact div_le_div_of_nonneg_right hexp hsqrt.le
    linarith
  · have hz' : t < |(z : ℝ)| / 4 := by linarith
    have h := heat1_small_t_bound_abs t ht z hz'
    have hexp : Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ |(z : ℝ)| := abs_nonneg _
      nlinarith
    linarith

lemma exp_neg_abs_summable_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hgeo : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  constructor
  · refine hgeo.congr ?_
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    have hcast : (((n : ℕ) : ℤ) : ℝ) = (n : ℝ) := by push_cast; rfl
    rw [hcast, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    ring
  · refine hgeo.congr ?_
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [show (((-(n : ℕ)) : ℤ) : ℝ) = -((n : ℝ)) by push_cast; ring]
    rw [abs_neg, abs_of_nonneg hn]
    ring

lemma heat1_exp_decay (t : ℝ) (ht : 0 < t) (z : ℤ) :
    |heat1 t z| ≤
      ((1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2)) *
        Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by
  have hCpos : 0 ≤ (1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2) := by positivity
  have hC1 : 1 ≤ (1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2) := by
    have h1 : 0 < 1 / Real.sqrt t := by positivity
    have h2 : 1 ≤ Real.exp (3 * t / 2) := by
      rw [Real.one_le_exp_iff]
      positivity
    nlinarith
  by_cases hz : |(z : ℝ)| ≤ 4 * t
  · have h := heat1_abs_le_one_add_inv_sqrt t ht z
    have hzexp : 1 ≤ Real.exp (3 * t / 2) * Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hnonneg : 0 ≤ |(z : ℝ)| := abs_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hzexp (by positivity : 0 ≤ 1 + 1 / Real.sqrt t)
    calc
      |heat1 t z| ≤ 1 + 1 / Real.sqrt t := h
      _ = (1 + 1 / Real.sqrt t) * 1 := by ring
      _ ≤ (1 + 1 / Real.sqrt t) *
          (Real.exp (3 * t / 2) * Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|)) := hmul
      _ = ((1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2)) *
          Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by ring
  · have hz' : t < |(z : ℝ)| / 4 := by linarith
    have h := heat1_small_t_bound_abs t ht z hz'
    have hle : Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) ≤
        ((1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2)) *
          Real.exp (-(3 / 8 : ℝ) * |(z : ℝ)|) := by
      exact le_mul_of_one_le_left (Real.exp_pos _).le hC1
    exact h.trans hle

lemma heat1_shift_summable (t : ℝ) (ht : 0 < t) (x : ℤ) {L : ℕ} (hL : 0 < L) :
    Summable (fun k : ℤ => |heat1 t (x + (k : ℤ) * (L : ℤ))|) := by
  let C : ℝ := (1 + 1 / Real.sqrt t) * Real.exp (3 * t / 2)
  have hC : 0 ≤ C := by positivity
  have hc : 0 < (3 / 8 : ℝ) * (L : ℝ) := by positivity
  have hgeo : Summable (fun k : ℤ =>
      C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)|) *
        Real.exp (-((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|)) := by
    have h := (exp_neg_abs_summable_int hc).mul_left
      (C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)|))
    simpa [mul_assoc] using h
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hgeo
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hineq : |((k : ℝ) * (L : ℝ))| - |(x : ℝ)| ≤ |((x : ℝ) + (k : ℝ) * (L : ℝ))| := by
    have := abs_sub_abs_le_abs_sub ((k : ℝ) * (L : ℝ)) (-(x : ℝ))
    simpa [sub_eq_add_neg, abs_neg, add_comm, add_left_comm, add_assoc] using this
  have hk : |((k : ℝ) * (L : ℝ))| = |(k : ℝ)| * (L : ℝ) := by
    rw [abs_mul, abs_of_pos hLpos]
  have hnorm : |heat1 t (x + (k : ℤ) * (L : ℤ))| ≤
      C * Real.exp (-(3 / 8 : ℝ) * |((x : ℝ) + (k : ℝ) * (L : ℝ))|) := by
    have hend := heat1_exp_decay t ht (x + (k : ℤ) * (L : ℤ))
    simpa [C, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hend
  have hbase : -(3 / 8 : ℝ) * |((x : ℝ) + (k : ℝ) * (L : ℝ))| ≤
      (3 / 8 : ℝ) * |(x : ℝ)| - ((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)| := by
    have := hineq
    rw [hk] at this
    nlinarith
  have hexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbase) hC
  calc
    |heat1 t (x + (k : ℤ) * (L : ℤ))| ≤
        C * Real.exp (-(3 / 8 : ℝ) * |((x : ℝ) + (k : ℝ) * (L : ℝ))|) := hnorm
    _ ≤ C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)|) *
          Real.exp (-((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|) := by
      have heq : C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)|) *
          Real.exp (-((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|) =
          C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)| -
            ((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|) := by
        rw [show C * Real.exp ((3 / 8 : ℝ) * |(x : ℝ)| -
            ((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|) =
            C * (Real.exp ((3 / 8 : ℝ) * |(x : ℝ)|) *
              Real.exp (-(((3 / 8 : ℝ) * (L : ℝ)) * |(k : ℝ)|))) by
          rw [sub_eq_add_neg, Real.exp_add]]
        ring
      rw [heq]
      exact hexp

lemma Fz_real_periodic (t : ℝ) (x : ℝ) :
    Fz t 0 ((x + 2 * Real.pi : ℝ) : ℂ) = Fz t 0 (x : ℂ) := by
  have h := Fz_periodic t 0 (x : ℂ)
  convert h using 2
  push_cast
  ring

lemma Fz_real_periodic_sub_int (t : ℝ) (z : ℤ) (x : ℝ) :
    Fz t 0 ((x - z * (2 * Real.pi) : ℝ) : ℂ) = Fz t 0 (x : ℂ) := by
  have hper : Function.Periodic (fun y : ℝ => Fz t 0 (y : ℂ)) (2 * Real.pi) := by
    intro y
    simpa using Fz_real_periodic t y
  have h := hper.sub_int_mul_eq (x := x) z
  simpa using h

noncomputable def heatF (t : ℝ) : C(AddCircle (2 * Real.pi), ℂ) := by
  haveI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  refine ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun x : ℝ => Fz t 0 (x : ℂ)), ?_⟩
  apply AddCircle.liftIoc_continuous
  · simp only [Fz_real_periodic t (-Real.pi)]
  · apply Continuous.continuousOn
    unfold Fz
    fun_prop

lemma heatF_coe (t : ℝ) (x : ℝ) :
    heatF t (x : AddCircle (2 * Real.pi)) = Fz t 0 (x : ℂ) := by
  haveI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  change AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun x : ℝ => Fz t 0 (x : ℂ)) (x : AddCircle (2 * Real.pi)) = Fz t 0 (x : ℂ)
  unfold AddCircle.liftIoc
  rw [Function.comp_apply, Set.domRestrict]
  rw [AddCircle.equivIoc]
  -- evaluate at quotient class x
  -- AddCircle.equivIoc is QuotientAddGroup.equivIocMod; reduce
  have hval : QuotientAddGroup.equivIocMod (p := (2 * Real.pi : ℝ))
      (by positivity) (-Real.pi) (x : AddCircle (2 * Real.pi)) =
      ⟨toIocMod (p := (2 * Real.pi : ℝ)) (by positivity) (-Real.pi) x,
        toIocMod_mem_Ioc _ _ _⟩ := rfl
  rw [hval]
  dsimp only
  -- need Fz(toIocMod)=Fz(x)
  let y := toIocMod (p := (2 * Real.pi : ℝ)) (by positivity) (-Real.pi) x
  have hx : x - y = (toIocDiv (p := (2 * Real.pi : ℝ)) (by positivity) (-Real.pi) x) *
      (2 * Real.pi) := by
    dsimp [y]
    rw [self_sub_toIocMod]
    simp [zsmul_eq_mul]
  -- hx as real equality; apply Fz_real_periodic_sub_int with z = div
  have hper := Fz_real_periodic_sub_int t
    (toIocDiv (p := (2 * Real.pi : ℝ)) (by positivity) (-Real.pi) x) x
  rw [show x - toIocDiv (p := (2 * Real.pi : ℝ)) (by positivity) (-Real.pi) x *
      (2 * Real.pi) = y by linarith [hx]] at hper
  exact hper

lemma intervalIntegral_odd_zero {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x)
    (hf : Continuous f) :
    ∫ x in (-Real.pi)..Real.pi, f x = 0 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := -Real.pi) (b := 0) (c := Real.pi)
    (f := f) (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)
  have hneg : ∫ x in (-Real.pi)..0, f x = -∫ x in 0..Real.pi, f x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := Real.pi)
    have h1 : ∫ x in (0 : ℝ)..Real.pi, f (-x) = -∫ x in 0..Real.pi, f x := by
      rw [show (fun x => f (-x)) = fun x => -f x from funext h]
      rw [intervalIntegral.integral_neg]
    rw [show -(0 : ℝ) = 0 by ring] at hcomp
    rw [h1] at hcomp
    exact hcomp.symm
  rw [← hsplit, hneg]
  ring

lemma integral_scaled_sin_zero (t : ℝ) (n : ℤ) :
    ∫ x in (-Real.pi)..Real.pi,
      Real.exp (-t * (2 - 2 * Real.cos x)) * Real.sin ((n : ℝ) * x) = 0 := by
  apply intervalIntegral_odd_zero
  · intro x
    have hcos : Real.cos (-x) = Real.cos x := Real.cos_neg x
    have hsin : Real.sin ((n : ℝ) * (-x)) = -Real.sin ((n : ℝ) * x) := by
      rw [mul_neg, Real.sin_neg]
    rw [hcos, hsin]
    ring
  · fun_prop

lemma Fz_zero_eq_ofReal (t : ℝ) (x : ℝ) :
    Fz t 0 (x : ℂ) = ((Real.exp (-t * (2 - 2 * Real.cos x)) : ℝ) : ℂ) := by
  unfold Fz
  have harg : -(t : ℂ) * (2 - Complex.exp ((x : ℂ) * Complex.I) -
      Complex.exp (-(x : ℂ) * Complex.I)) =
      ((-t * (2 - 2 * Real.cos x) : ℝ) : ℂ) := by
    have hsum : Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
        ((2 * Real.cos x : ℝ) : ℂ) := by
      rw [Complex.exp_ofReal_mul_I,
        show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
      ring
    rw [show 2 - Complex.exp ((x : ℂ) * Complex.I) -
        Complex.exp (-(x : ℂ) * Complex.I) =
        2 - (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) by ring]
    rw [hsum]
    push_cast
    ring
  simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, harg]
  exact (Complex.ofReal_exp _).symm

lemma fourierCoeff_heatF (t : ℝ) (n : ℤ) :
    fourierCoeff (heatF t) n = ((heat1 t n : ℝ) : ℂ) := by
  haveI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  rw [fourierCoeff_eq_intervalIntegral (heatF t) n (-Real.pi)]
  have hint : (∫ x in (-Real.pi)..(-Real.pi) + 2 * Real.pi,
      fourier (-n) (x : AddCircle (2 * Real.pi)) • heatF t (x : AddCircle (2 * Real.pi))) =
      ∫ x in (-Real.pi)..Real.pi,
        fourier (-n) (x : AddCircle (2 * Real.pi)) • Fz t 0 (x : ℂ) := by
    rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [heatF_coe]
  rw [hint]
  have hpoint : ∀ x : ℝ,
      fourier (-n) (x : AddCircle (2 * Real.pi)) • Fz t 0 (x : ℂ) =
        ((Real.exp (-t * (2 - 2 * Real.cos x)) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((Real.exp (-t * (2 - 2 * Real.cos x)) *
            Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
    intro x
    rw [Fz_zero_eq_ofReal]
    have hfourier : @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) =
        Complex.exp (((-(n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      field_simp [Real.pi_pos.ne']
    rw [hfourier, smul_eq_mul]
    rw [show (-(n : ℝ) * x : ℝ) = -((n : ℝ) * x) by ring]
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have hcongr : (∫ x in (-Real.pi)..Real.pi,
      fourier (-n) (x : AddCircle (2 * Real.pi)) • Fz t 0 (x : ℂ)) =
      ∫ x in (-Real.pi)..Real.pi,
        (((Real.exp (-t * (2 - 2 * Real.cos x)) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((Real.exp (-t * (2 - 2 * Real.cos x)) *
            Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hpoint x
  rw [hcongr]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    rw [integral_scaled_sin_zero]
    have hreal : (∫ x in (-Real.pi)..Real.pi,
        Real.exp (-t * (2 - 2 * Real.cos x)) * Real.cos ((n : ℝ) * x)) =
        2 * Real.pi * heat1 t n := by
      unfold heat1
      field_simp [Real.pi_pos.ne']
    rw [hreal]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    rw [show ((2 * Real.pi * heat1 t n : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) * (heat1 t n : ℂ) by push_cast; ring]
    rw [Complex.real_smul]
    push_cast
    field_simp [Real.pi_pos.ne']
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

lemma heat1_int_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℤ => |heat1 t n|) := by
  have hC : 0 ≤ Real.exp (3 * t / 2) / Real.sqrt t := by positivity
  have hsumGeo : Summable (fun n : ℤ =>
      ((1 + (Real.sqrt t)⁻¹) * Real.exp (3 * t / 2)) * Real.exp (-(3 / 8 : ℝ) * |(n : ℝ)|)) := by
    simpa [mul_assoc] using (exp_neg_abs_summable_int (c := (3 / 8 : ℝ)) (by norm_num)).mul_left
      ((1 + (Real.sqrt t)⁻¹) * Real.exp (3 * t / 2))
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hsumGeo
  simpa using heat1_exp_decay t ht n

lemma heatF_fourier_series (t : ℝ) (ht : 0 < t) (θ : ℝ) :
    HasSum (fun n : ℤ => (heat1 t n : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) (Fz t 0 (θ : ℂ)) := by
  have hsum : Summable (fun n : ℤ => fourierCoeff (heatF t) n) := by
    refine Summable.of_norm_bounded (heat1_int_summable t ht) ?_
    intro n
    rw [fourierCoeff_heatF]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := heatF t) hsum
    (θ : AddCircle (2 * Real.pi))
  -- transform hpt terms
  have hterm : ∀ n : ℤ,
      fourierCoeff (heatF t) n • @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) =
        (heat1 t n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    intro n
    rw [fourierCoeff_heatF]
    rw [fourier_coe_apply]
    -- norm scalar action
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ)) /
        ((2 * Real.pi : ℝ) : ℂ) = Complex.I * (n : ℂ) * (θ : ℂ) := by
      have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rw [harg, smul_eq_mul]
  have hpt' : HasSum (fun n : ℤ => fourierCoeff (heatF t) n •
      @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi)))
      (heatF t (θ : AddCircle (2 * Real.pi))) := hpt
  have := hpt'
  rw [show (fun n : ℤ => fourierCoeff (heatF t) n •
      @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi))) =
      fun n : ℤ => (heat1 t n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) from funext hterm] at this
  rwa [heatF_coe] at this

lemma grid_point (L : ℕ) (hL : 0 < L) (d : ℤ) :
    ∑ j ∈ Finset.range L,
      Complex.exp (Complex.I * (d : ℂ) *
        (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ)) =
      if (L : ℤ) ∣ d then (L : ℂ) else 0 := by
  have hLneR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLneC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hdiv : (L : ℤ) ∣ d
  · obtain ⟨k, hk⟩ := hdiv
    rw [if_pos ⟨k, hk⟩]
    have hterm : ∀ j ∈ Finset.range L,
        Complex.exp (Complex.I * (d : ℂ) *
          (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ)) = 1 := by
      intro j hj
      rw [hk]
      have hexp : Complex.I * (((L : ℤ) * k : ℤ) : ℂ) *
          (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ) =
          ((k * (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hLneC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (k * (j : ℤ))
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [if_neg hdiv]
    set w : ℂ := Complex.exp (Complex.I * (d : ℂ) *
      (((2 * Real.pi / (L : ℝ)) : ℝ) : ℂ)) with hwdef
    have hw : w ≠ 1 := by
      intro hw1
      have h := (Complex.exp_eq_one_iff.mp hw1)
      obtain ⟨k, hk⟩ := h
      have hk' := hk
      push_cast at hk'
      have hmul := congrArg (fun z : ℂ => z * (L : ℂ)) hk'
      field_simp [hLneC] at hmul
      have h4 : d = (L : ℤ) * k := by exact_mod_cast hmul
      exact hdiv ⟨k, h4⟩
    -- geometric sum
    have hwpow : ∀ j : ℕ, w ^ j =
        Complex.exp (Complex.I * (d : ℂ) *
          (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ)) := by
      intro j
      rw [hwdef, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hLneC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hsum := geom_sum_eq hw L
    have hsum' : ∑ j ∈ Finset.range L,
        Complex.exp (Complex.I * (d : ℂ) *
          (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ)) =
        (w ^ L - 1) / (w - 1) := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro j hj
      exact (hwpow j).symm
    rw [hsum']
    have hwL : w ^ L = 1 := by
      have h := hwpow L
      rw [h]
      have hreal : (2 * Real.pi * (L : ℝ) / (L : ℝ)) = 2 * Real.pi := by
        field_simp [hLneR]
      rw [hreal]
      have harg : Complex.I * (d : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hwL]
    simp

noncomputable def gridTheta (L : ℕ) (j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (L : ℝ)

noncomputable def heat1Cycle (t : ℝ) (L : ℕ) (x : ℤ) : ℝ :=
  ∑' m : ℤ, heat1 t (x + (m : ℤ) * (L : ℤ))

lemma heat1Cycle_eq_grid (t : ℝ) (ht : 0 < t) (L : ℕ) (hL : 0 < L) (x : ℤ) :
    (L : ℂ) * (heat1Cycle t L x : ℂ) =
      ∑ j ∈ Finset.range L,
        Fz t 0 (gridTheta L j : ℂ) *
          Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L j : ℂ))) := by
  let θ : ℕ → ℝ := gridTheta L
  let F : ℤ → ℂ := fun n =>
    (heat1 t n : ℂ) * (if (L : ℤ) ∣ (n - x) then (L : ℂ) else 0)
  have hHas : HasSum (fun n : ℤ =>
      ∑ j ∈ Finset.range L,
        ((heat1 t n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ))) *
          Complex.exp (-(Complex.I * (x : ℂ) * (θ j : ℂ))))
      (∑ j ∈ Finset.range L,
        Fz t 0 (θ j : ℂ) * Complex.exp (-(Complex.I * (x : ℂ) * (θ j : ℂ)))) := by
    apply hasSum_sum
    intro j hj
    exact (heatF_fourier_series t ht (θ j)).mul_right _
  have htsum := hHas.tsum_eq
  have hFsum : (fun n : ℤ => ∑ j ∈ Finset.range L,
        ((heat1 t n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ))) *
          Complex.exp (-(Complex.I * (x : ℂ) * (θ j : ℂ)))) = F := by
    funext n
    have hterm : ∀ j ∈ Finset.range L,
        ((heat1 t n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ))) *
          Complex.exp (-(Complex.I * (x : ℂ) * (θ j : ℂ))) =
        (heat1 t n : ℂ) * Complex.exp (Complex.I * ((n - x : ℤ) : ℂ) * (θ j : ℂ)) := by
      intro j hj
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    congr 1
    have hgrid := grid_point L hL (n - x)
    have hθ : ∀ j ∈ Finset.range L,
        Complex.exp (Complex.I * ((n - x : ℤ) : ℂ) * (θ j : ℂ)) =
        Complex.exp (Complex.I * ((n - x : ℤ) : ℂ) *
          (((2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ)) := by
      intro j hj
      rfl
    rw [Finset.sum_congr rfl hθ]
    exact hgrid
  have hFtsum : (∑' n : ℤ, F n) =
      ∑ j ∈ Finset.range L,
        Fz t 0 (θ j : ℂ) * Complex.exp (-(Complex.I * (x : ℂ) * (θ j : ℂ))) := by
    rw [← hFsum]
    exact htsum
  -- summability of shifted heat1 in C
  have habs : Summable (fun m : ℤ => |heat1 t (x + (m : ℤ) * (L : ℤ))|) :=
    heat1_shift_summable t ht x hL
  have hCsum : Summable (fun m : ℤ => (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) := by
    refine Summable.of_norm_bounded habs ?_
    intro m
    simpa [Complex.norm_real, Real.norm_eq_abs] using le_rfl
  have hg_sum : Summable (fun m : ℤ => (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) :=
    hCsum.mul_left (L : ℂ)
  -- reindex F's tsum by m
  have hLneC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLneZ : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hinj : Function.Injective (fun m : Function.support (fun m : ℤ =>
      (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) =>
        x + (m : ℤ) * (L : ℤ)) := by
    intro m m' hmm
    have hval : (m : ℤ) = (m' : ℤ) := by
      have h1 : ((m : ℤ) - (m' : ℤ)) * (L : ℤ) = 0 := by
        have := hmm
        dsimp only at this
        linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · omega
      · exact absurd h2 hLneZ
    exact Subtype.ext hval
  have hsub : Function.support F ⊆ Set.range (fun m : Function.support (fun m : ℤ =>
      (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) =>
        x + (m : ℤ) * (L : ℤ)) := by
    intro n hn
    have hn' : (heat1 t n : ℂ) *
        (if (L : ℤ) ∣ (n - x) then (L : ℂ) else 0) ≠ 0 := by
      simpa [F] using hn
    by_cases hdiv : (L : ℤ) ∣ (n - x)
    · have hprod : (heat1 t n : ℂ) * (L : ℂ) ≠ 0 := by
        simpa [if_pos hdiv] using hn'
      have hheat : (heat1 t n : ℂ) ≠ 0 := left_ne_zero_of_mul hprod
      obtain ⟨k, hk⟩ := hdiv
      have hnk : n = x + k * (L : ℤ) := by
        have : (n - x) = k * (L : ℤ) := by simpa [mul_comm] using hk
        linarith
      have hgexp : (L : ℂ) * (heat1 t (x + k * (L : ℤ)) : ℂ) ≠ 0 := by
        apply mul_ne_zero hLneC
        simpa [hnk] using hheat
      refine ⟨⟨k, hgexp⟩, ?_⟩
      dsimp only
      exact hnk.symm
    · simp [hdiv] at hn'
  have hfg : ∀ m : Function.support (fun m : ℤ =>
      (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)),
      F (x + (m : ℤ) * (L : ℤ)) =
        (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ) := by
    intro m
    have hdiv : (L : ℤ) ∣ (x + (m : ℤ) * (L : ℤ) - x) := by
      refine ⟨(m : ℤ), ?_⟩
      ring
    simp [F, hdiv, mul_comm]
  have hbij := tsum_eq_tsum_of_ne_zero_bij
    (f := F)
    (g := fun m : ℤ => (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ))
    (fun m : Function.support (fun m : ℤ =>
      (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) =>
        x + (m : ℤ) * (L : ℤ)) hinj hsub hfg
  have hLsum : (∑' m : ℤ, (L : ℂ) * (heat1 t (x + (m : ℤ) * (L : ℤ)) : ℂ)) =
      (L : ℂ) * ((heat1Cycle t L x : ℝ) : ℂ) := by
    rw [tsum_mul_left]
    congr 1
    unfold heat1Cycle
    exact (Complex.ofReal_tsum (fun m : ℤ => heat1 t (x + (m : ℤ) * (L : ℤ)))).symm
  rw [← hLsum, ← hbij, hFtsum]

noncomputable def heat1Image (t : ℝ) (L : ℕ) (x : ℤ) : ℝ :=
  ∑' m : ℤ, if m = 0 then 0 else heat1 t (x + (m : ℤ) * (L : ℤ))

lemma heat1Image_eq_cycle_sub (t : ℝ) (ht : 0 < t) (L : ℕ) (hL : 0 < L) (x : ℤ) :
    heat1Cycle t L x = heat1 t x + heat1Image t L x := by
  unfold heat1Cycle heat1Image
  have hsum_abs := heat1_shift_summable t ht x hL
  have hsum : Summable (fun m : ℤ => heat1 t (x + (m : ℤ) * (L : ℤ))) := by
    refine Summable.of_norm_bounded hsum_abs ?_
    intro m
    simpa [Real.norm_eq_abs] using le_rfl
  have h := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  simpa [Int.cast_zero, zero_mul, add_zero] using h

lemma heat1Image_summable (t : ℝ) (ht : 0 < t) (L : ℕ) (hL : 0 < L) (x : ℤ) :
    Summable (fun m : ℤ => if m = 0 then 0 else heat1 t (x + (m : ℤ) * (L : ℤ))) := by
  have hsum_abs := heat1_shift_summable t ht x hL
  refine Summable.of_norm_bounded hsum_abs ?_
  intro m
  by_cases hm : m = 0
  · simp [hm, abs_nonneg]
  · simp [hm, Real.norm_eq_abs]

lemma tsum_int_nonzero_exp_neg_abs_eq {a : ℝ} (ha : 0 < a) :
    (∑' m : ℤ, if m = 0 then 0 else Real.exp (-a * |(m : ℝ)|)) =
      2 / (Real.exp a - 1) := by
  let f : ℤ → ℝ := fun m => if m = 0 then 0 else Real.exp (-a * |(m : ℝ)|)
  let g : ℤ → ℝ := fun m => Real.exp (-a * |(m : ℝ)|)
  have hg : Summable g := exp_neg_abs_summable_int ha
  have hf_nonneg : ∀ m, 0 ≤ f m := by
    intro m
    by_cases hm : m = 0
    · simp [f, hm]
    · simp [f, hm, Real.exp_pos _ |>.le]
  have hf_le_g : ∀ m, f m ≤ g m := by
    intro m
    by_cases hm : m = 0
    · simp [f, g, hm, Real.exp_pos _ |>.le]
    · simp [f, g, hm]
  have hf : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le_g hg
  have hf_even : Function.Even f := by
    intro m
    by_cases hm : m = 0
    · simp [f, hm]
    · have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm
      simp [f, hm, hneg_ne, abs_neg]
  have htsum := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := f) hf_even hf
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, zero_add] at htsum
  -- bound pnat tsum via nat
  have hnat : (∑' n : ℕ+, f ((n : ℕ) : ℤ)) =
      ∑' n : ℕ, Real.exp (-a) * (Real.exp (-a)) ^ n := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f ((n : ℕ) : ℤ))]
    apply tsum_congr
    intro n
    have hpos : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [f, hpos, if_false]
    rw [show (((n + 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [show -a * ((n : ℝ) + 1) = -a + (n : ℝ) * (-a) by ring,
      Real.exp_add, Real.exp_nat_mul]
  rw [hnat] at htsum
  have hsumNat : Summable (fun n : ℕ => Real.exp (-a) * (Real.exp (-a)) ^ n) := by
    have hr : Real.exp (-a) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  have hgeom : (∑' n : ℕ, Real.exp (-a) * (Real.exp (-a)) ^ n) =
      Real.exp (-a) * (1 - Real.exp (-a))⁻¹ := by
    rw [tsum_mul_left]
    have hr : Real.exp (-a) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  rw [hgeom] at htsum
  -- htsum: tsum f = 2 * (exp(-a)/(1-exp(-a)))
  have htsum' : (∑' m : ℤ, f m) =
      2 * (Real.exp (-a) * (1 - Real.exp (-a))⁻¹) := by
    simpa [two_nsmul, two_mul] using htsum
  have hcalc : Real.exp (-a) * (1 - Real.exp (-a))⁻¹ =
      Real.exp (-a) / (1 - Real.exp (-a)) := by ring
  rw [htsum', hcalc]
  have hpos : Real.exp a ≠ 1 := by
    intro h
    have hlt : Real.exp 0 < Real.exp a := Real.exp_lt_exp.mpr ha
    rw [h, Real.exp_zero] at hlt
    exact lt_irrefl _ hlt
  have hrew : Real.exp (-a) / (1 - Real.exp (-a)) =
      1 / (Real.exp a - 1) := by
    rw [Real.exp_neg]
    field_simp [hpos]
  rw [hrew]
  field_simp

lemma tsum_int_nonzero_exp_neg_abs_le {a : ℝ} (ha : 0 < a) :
    (∑' m : ℤ, if m = 0 then 0 else Real.exp (-a * |(m : ℝ)|)) ≤ 2 / a := by
  rw [tsum_int_nonzero_exp_neg_abs_eq ha]
  have hden : 0 < Real.exp a - 1 := by
    have hpos : 0 < a := ha
    have h := Real.add_one_le_exp a
    have hpos2 : 0 < Real.exp a := Real.exp_pos a
    linarith
  rw [div_le_div_iff₀ hden ha]
  have hineq : a ≤ Real.exp a - 1 := by
    have := Real.add_one_le_exp a
    linarith
  nlinarith

lemma tsum_int_nonzero_exp_neg_abs_le_exp {a : ℝ} (ha : 1 ≤ a) :
    (∑' m : ℤ, if m = 0 then 0 else Real.exp (-a * |(m : ℝ)|)) ≤
      4 * Real.exp (-a) := by
  have ha0 : 0 < a := by linarith
  rw [tsum_int_nonzero_exp_neg_abs_eq ha0]
  have hpos : 0 < Real.exp a - 1 := by
    have h2 : 2 ≤ Real.exp a := by
      have h1 := Real.exp_le_exp.mpr ha
      have h2 : 2 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      linarith
    linarith
  rw [div_le_iff₀ hpos]
  have h2 : 2 ≤ Real.exp a := by
    have h1 := Real.exp_le_exp.mpr ha
    have h2 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hexp_pos := Real.exp_pos (-a)
  have hmul : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, show -a + a = 0 by ring, Real.exp_zero]
  nlinarith

noncomputable def imageA1 (t : ℝ) (L : ℕ) : ℝ :=
  9 * (L : ℝ) ^ 2 / (128 * t)

noncomputable def imageA2 (L : ℕ) : ℝ :=
  9 * (L : ℝ) / 32

lemma image_dist_ge {L : ℕ} (hL : 4 ≤ L) {x : ℤ}
    (hx : |(x : ℝ)| ≤ (L : ℝ) / 4) {m : ℤ} (hm : m ≠ 0) :
    (3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)| ≤ |((x : ℝ) + (m : ℝ) * (L : ℝ))| := by
  have hm1Z : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have hcast : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := Int.cast_abs
    rw [← hcast]
    exact_mod_cast hm1Z
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have htri : |((m : ℝ) * (L : ℝ))| - |(x : ℝ)| ≤
      |(x : ℝ) + (m : ℝ) * (L : ℝ)| := by
    have := abs_sub_abs_le_abs_sub ((m : ℝ) * (L : ℝ)) (-(x : ℝ))
    simpa [sub_eq_add_neg, abs_neg, add_comm, add_left_comm, add_assoc] using this
  have hmL : |((m : ℝ) * (L : ℝ))| = |(m : ℝ)| * (L : ℝ) := by
    rw [abs_mul, abs_of_pos hLpos]
  rw [hmL] at htri
  nlinarith

lemma image_term_abs_le {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L) {x : ℤ}
    (hx : |(x : ℝ)| ≤ (L : ℝ) / 4) {m : ℤ} (hm : m ≠ 0) :
    |heat1 t (x + m * (L : ℤ))| ≤
      Real.exp (-(imageA1 t L) * |(m : ℝ)|) / Real.sqrt t +
        Real.exp (-(imageA2 L) * |(m : ℝ)|) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hdist := image_dist_ge hL hx hm
  have hdist_nonneg : 0 ≤ |(x : ℝ) + (m : ℝ) * (L : ℝ)| := abs_nonneg _
  have hc_nonneg : 0 ≤ (3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)| := by positivity
  have hsq_ge : ((3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)|) ^ 2 ≤
      |(x : ℝ) + (m : ℝ) * (L : ℝ)| ^ 2 := by
    nlinarith
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    have hcast : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := Int.cast_abs
    rw [← hcast]
    exact_mod_cast hZ
  have hmsq_ge : |(m : ℝ)| ≤ |(m : ℝ)| ^ 2 := by
    nlinarith [abs_nonneg (m : ℝ)]
  have ha1_nonneg : 0 ≤ imageA1 t L := by
    dsimp [imageA1]
    positivity
  have hgauss_exp : ((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2 / (8 * t) ≥
      imageA1 t L * |(m : ℝ)| := by
    have hstep : ((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2 ≥
        ((3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)|) ^ 2 := by
      rw [sq_abs] at hsq_ge
      exact hsq_ge
    have hdiv := div_le_div_of_nonneg_right hstep (by positivity : 0 ≤ 8 * t)
    have hcalc : (((3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)|) ^ 2) / (8 * t) =
        imageA1 t L * (|(m : ℝ)| ^ 2) := by
      dsimp [imageA1]
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_left hmsq_ge ha1_nonneg
    rw [hcalc] at hdiv
    linarith
  have hsmall_exp : (3 / 8 : ℝ) * |(x : ℝ) + (m : ℝ) * (L : ℝ)| ≥
      imageA2 L * |(m : ℝ)| := by
    have hcalc : (3 / 8 : ℝ) * ((3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)|) =
        imageA2 L * |(m : ℝ)| := by
      dsimp [imageA2]
      ring
    have := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 3 / 8)
    linarith
  have h := heat1_universal_bound t ht (x + m * (L : ℤ))
  have hrew : (x : ℝ) + (m : ℝ) * (L : ℝ) =
      (((x + m * (L : ℤ) : ℤ)) : ℝ) := by
    push_cast
    ring
  -- rewrite h coordinates to (x + m*L)
  have h' : |heat1 t (x + m * (L : ℤ))| ≤
      Real.exp (-(((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2) / (8 * t)) / Real.sqrt t +
        Real.exp (-(3 / 8 : ℝ) * |(x : ℝ) + (m : ℝ) * (L : ℝ)|) := by
    have hh := h
    rw [← hrew] at hh
    simpa using hh
  have hgauss_le : Real.exp (-(((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2) / (8 * t)) ≤
      Real.exp (-(imageA1 t L) * |(m : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    rw [show -(imageA1 t L) * |(m : ℝ)| = -(imageA1 t L * |(m : ℝ)|) by ring]
    rw [show -(((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2) / (8 * t) =
        -((((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2) / (8 * t)) by ring]
    linarith [hgauss_exp]
  have hsmall_le : Real.exp (-(3 / 8 : ℝ) * |(x : ℝ) + (m : ℝ) * (L : ℝ)|) ≤
      Real.exp (-(imageA2 L) * |(m : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    rw [show -(imageA2 L) * |(m : ℝ)| = -(imageA2 L * |(m : ℝ)|) by ring]
    linarith [hsmall_exp]
  have hsqrt : 0 ≤ 1 / Real.sqrt t := by positivity
  calc
    |heat1 t (x + m * (L : ℤ))| ≤
        Real.exp (-(((x : ℝ) + (m : ℝ) * (L : ℝ)) ^ 2) / (8 * t)) / Real.sqrt t +
          Real.exp (-(3 / 8 : ℝ) * |(x : ℝ) + (m : ℝ) * (L : ℝ)|) := h'
    _ ≤ Real.exp (-(imageA1 t L) * |(m : ℝ)|) / Real.sqrt t +
          Real.exp (-(imageA2 L) * |(m : ℝ)|) := by
      gcongr

lemma summable_gated_exp {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else Real.exp (-a * |(m : ℝ)|)) := by
  have hg := exp_neg_abs_summable_int ha
  refine Summable.of_nonneg_of_le ?_ ?_ hg
  · intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Real.exp_pos _ |>.le]
  · intro m
    by_cases hm : m = 0
    · simp [hm, Real.exp_pos _ |>.le]
    · simp [hm]

lemma heat1Image_abs_le {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L) {x : ℤ}
    (hx : |(x : ℝ)| ≤ (L : ℝ) / 4) :
    |heat1Image t L x| ≤
      256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) +
        4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsum_abs := heat1_shift_summable t ht x (by omega : 0 < L)
  have hsum_gate_abs : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) := by
    refine Summable.of_norm_bounded hsum_abs ?_
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Real.norm_eq_abs]
  have hsum_gate : Summable (fun m : ℤ =>
      ‖if m = 0 then (0 : ℝ) else heat1 t (x + (m : ℤ) * (L : ℤ))‖) := by
    refine hsum_gate_abs.congr ?_
    intro m
    by_cases hm : m = 0 <;> simp [hm, Real.norm_eq_abs]
  have ha1 : 0 < imageA1 t L := by
    dsimp [imageA1]
    positivity
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha2 : 1 ≤ imageA2 L := by
    dsimp [imageA2]
    nlinarith
  have ha2pos : 0 < imageA2 L := by linarith
  have hgate_u : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else
        (1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|)) := by
    have h := (summable_gated_exp ha1).mul_left (1 / Real.sqrt t)
    simpa [Finset.mul_sum] using h
  have hgate_v : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else
        Real.exp (-(imageA2 L) * |(m : ℝ)|)) :=
    summable_gated_exp ha2pos
  have hgate_uv : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else
        ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
          Real.exp (-(imageA2 L) * |(m : ℝ)|))) := by
    refine (hgate_u.add hgate_v).congr ?_
    intro m
    by_cases hm : m = 0 <;> simp [hm]
  have hbound_terms : ∀ m : ℤ,
      (if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) ≤
        if m = 0 then (0 : ℝ) else
          ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
            Real.exp (-(imageA2 L) * |(m : ℝ)|)) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, if_false]
      have h := image_term_abs_le ht hL hx hm
      have hdiv : Real.exp (-(imageA1 t L) * |(m : ℝ)|) / Real.sqrt t =
          (1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) := by ring
      rw [hdiv] at h
      exact h
  have hsum_le : (∑' m : ℤ,
      if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) ≤
      ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
          Real.exp (-(imageA2 L) * |(m : ℝ)|)) := by
    exact Summable.tsum_le_tsum hbound_terms hsum_gate_abs hgate_uv
  have hsplit : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
          Real.exp (-(imageA2 L) * |(m : ℝ)|))) =
      (1 / Real.sqrt t) * (∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-(imageA1 t L) * |(m : ℝ)|)) +
        (∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-(imageA2 L) * |(m : ℝ)|)) := by
    rw [show (fun m : ℤ => if m = 0 then (0 : ℝ) else
        ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
          Real.exp (-(imageA2 L) * |(m : ℝ)|))) =
        (fun m : ℤ => (if m = 0 then (0 : ℝ) else
          (1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|)) +
          (if m = 0 then (0 : ℝ) else
            Real.exp (-(imageA2 L) * |(m : ℝ)|))) by
      funext m
      by_cases hm : m = 0 <;> simp [hm]]
    rw [Summable.tsum_add hgate_u hgate_v]
    rw [show (fun m : ℤ => if m = 0 then (0 : ℝ) else
          (1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|)) =
        (fun m : ℤ => (1 / Real.sqrt t) * (if m = 0 then (0 : ℝ) else
          Real.exp (-(imageA1 t L) * |(m : ℝ)|))) by
      funext m; by_cases hm : m = 0 <;> simp [hm]]
    rw [tsum_mul_left]
  have hgu : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
      Real.exp (-(imageA1 t L) * |(m : ℝ)|)) ≤ 2 / imageA1 t L :=
    tsum_int_nonzero_exp_neg_abs_le ha1
  have hgv : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
      Real.exp (-(imageA2 L) * |(m : ℝ)|)) ≤ 4 * Real.exp (-(imageA2 L)) :=
    tsum_int_nonzero_exp_neg_abs_le_exp ha2
  have hupper : (1 / Real.sqrt t) * (∑' m : ℤ, if m = 0 then (0 : ℝ) else
      Real.exp (-(imageA1 t L) * |(m : ℝ)|)) ≤
      (1 / Real.sqrt t) * (2 / imageA1 t L) := by
    exact mul_le_mul_of_nonneg_left hgu (by positivity)
  have hcalc : (1 / Real.sqrt t) * (2 / imageA1 t L) =
      256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) := by
    dsimp [imageA1]
    field_simp [hLne, hsqrt_pos.ne']
    rw [Real.sq_sqrt ht.le]
    ring
  have hcalc2 : imageA2 L = (9 / 32 : ℝ) * (L : ℝ) := by
    dsimp [imageA2]
    ring
  have hbound : (1 / Real.sqrt t) * (2 / imageA1 t L) +
      4 * Real.exp (-(imageA2 L)) =
      256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) +
        4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := by
    rw [hcalc]
    have hexp : Real.exp (-(imageA2 L)) =
        Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := by
      rw [hcalc2]
      congr 1
      ring
    rw [hexp]
  calc
    |heat1Image t L x| = ‖heat1Image t L x‖ := by rw [Real.norm_eq_abs]
    _ = ‖∑' m : ℤ, (if m = 0 then (0 : ℝ) else
        heat1 t (x + (m : ℤ) * (L : ℤ)))‖ := rfl
    _ ≤ ∑' m : ℤ, ‖if m = 0 then (0 : ℝ) else
        heat1 t (x + (m : ℤ) * (L : ℤ))‖ := norm_tsum_le_tsum_norm hsum_gate
    _ = ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        |heat1 t (x + (m : ℤ) * (L : ℤ))| := by
      apply tsum_congr
      intro m
      by_cases hm : m = 0 <;> simp [hm, Real.norm_eq_abs]
    _ ≤ ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        ((1 / Real.sqrt t) * Real.exp (-(imageA1 t L) * |(m : ℝ)|) +
          Real.exp (-(imageA2 L) * |(m : ℝ)|)) := hsum_le
    _ ≤ (1 / Real.sqrt t) * (2 / imageA1 t L) + 4 * Real.exp (-(imageA2 L)) := by
      rw [hsplit]
      linarith
    _ = 256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) +
        4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := hbound

lemma exp_neg_le_two_div_sq {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) ≤ 2 / a ^ 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg ha.le
  have hsquare : a ^ 2 / 2 ≤ Real.exp a := by linarith
  have hpos : 0 < Real.exp a := Real.exp_pos a
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos (by positivity : 0 < a ^ 2)]
  have hmul : 1 * a ^ 2 ≤ 2 * Real.exp a := by linarith
  linarith

lemma heat1Image_abs_le_small {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L) {x : ℤ}
    (hx : |(x : ℝ)| ≤ (L : ℝ) / 4)
    (htsmall : t < 3 * (L : ℝ) / 16) :
    |heat1Image t L x| ≤ 4 * Real.exp (-(imageA2 L)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha2 : 1 ≤ imageA2 L := by
    dsimp [imageA2]
    nlinarith
  have ha2pos : 0 < imageA2 L := by linarith
  have hsum_abs := heat1_shift_summable t ht x (by omega : 0 < L)
  have hsum_gate_abs : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) := by
    refine Summable.of_norm_bounded hsum_abs ?_
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Real.norm_eq_abs]
  have hsum_gate : Summable (fun m : ℤ =>
      ‖if m = 0 then (0 : ℝ) else heat1 t (x + (m : ℤ) * (L : ℤ))‖) := by
    refine hsum_gate_abs.congr ?_
    intro m
    by_cases hm : m = 0 <;> simp [hm, Real.norm_eq_abs]
  have hgate_exp : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℝ) else Real.exp (-(imageA2 L) * |(m : ℝ)|)) :=
    summable_gated_exp ha2pos
  have hbound_terms : ∀ m : ℤ,
      (if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) ≤
        if m = 0 then (0 : ℝ) else Real.exp (-(imageA2 L) * |(m : ℝ)|) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, if_false]
      have hdist := image_dist_ge hL hx hm
      have hc : (3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)| = (3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)| := rfl
      have ht' : t < |((x : ℝ) + (m : ℝ) * (L : ℝ))| / 4 := by
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have hZ : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
          have hcast : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := Int.cast_abs
          rw [← hcast]
          exact_mod_cast hZ
        have hdist2 : (3 / 4 : ℝ) * (L : ℝ) ≤
            (3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)| := by
          have : 0 ≤ (3 / 4 : ℝ) * (L : ℝ) := by positivity
          nlinarith
        nlinarith
      have hrew : ((x + (m : ℤ) * (L : ℤ) : ℤ) : ℝ) =
          (x : ℝ) + (m : ℝ) * (L : ℝ) := by push_cast; ring
      have ht'' : t < |((x + (m : ℤ) * (L : ℤ) : ℤ) : ℝ)| / 4 := by
        simpa [hrew] using ht'
      have hsmall := heat1_small_t_bound_abs t ht (x + (m : ℤ) * (L : ℤ)) ht''
      have hsmall' : |heat1 t (x + (m : ℤ) * (L : ℤ))| ≤
          Real.exp (-(3 / 8 : ℝ) * |((x : ℝ) + (m : ℝ) * (L : ℝ))|) := by
        simpa [hrew] using hsmall
      have hcalc : (3 / 8 : ℝ) * ((3 / 4 : ℝ) * (L : ℝ) * |(m : ℝ)|) =
          imageA2 L * |(m : ℝ)| := by
        dsimp [imageA2]
        ring
      have hexp_arg : (3 / 8 : ℝ) * |((x : ℝ) + (m : ℝ) * (L : ℝ))| ≥
          imageA2 L * |(m : ℝ)| := by
        have := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 3 / 8)
        linarith
      calc
        |heat1 t (x + (m : ℤ) * (L : ℤ))| ≤
            Real.exp (-(3 / 8 : ℝ) * |((x : ℝ) + (m : ℝ) * (L : ℝ))|) := hsmall'
        _ ≤ Real.exp (-(imageA2 L) * |(m : ℝ)|) := by
          apply Real.exp_le_exp.mpr
          rw [show -(imageA2 L) * |(m : ℝ)| = -(imageA2 L * |(m : ℝ)|) by ring]
          linarith
  have hsum_le : (∑' m : ℤ,
      if m = 0 then (0 : ℝ) else |heat1 t (x + (m : ℤ) * (L : ℤ))|) ≤
      ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-(imageA2 L) * |(m : ℝ)|) :=
    Summable.tsum_le_tsum hbound_terms hsum_gate_abs hgate_exp
  have htsum := tsum_int_nonzero_exp_neg_abs_le_exp ha2
  calc
    |heat1Image t L x| = ‖heat1Image t L x‖ := by rw [Real.norm_eq_abs]
    _ = ‖∑' m : ℤ, (if m = 0 then (0 : ℝ) else
        heat1 t (x + (m : ℤ) * (L : ℤ)))‖ := rfl
    _ ≤ ∑' m : ℤ, ‖if m = 0 then (0 : ℝ) else
        heat1 t (x + (m : ℤ) * (L : ℤ))‖ := norm_tsum_le_tsum_norm hsum_gate
    _ = ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        |heat1 t (x + (m : ℤ) * (L : ℤ))| := by
      apply tsum_congr
      intro m
      by_cases hm : m = 0 <;> simp [hm, Real.norm_eq_abs]
    _ ≤ ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-(imageA2 L) * |(m : ℝ)|) := hsum_le
    _ ≤ 4 * Real.exp (-(imageA2 L)) := htsum

noncomputable def centeredIdx (L : ℕ) (j : ℕ) : ℤ :=
  if 2 * j ≤ L then (j : ℤ) else (j : ℤ) - (L : ℤ)

lemma centeredIdx_injOn (L : ℕ) :
    Set.InjOn (centeredIdx L) (↑(Finset.range L) : Set ℕ) := by
  intro j hj k hk hjk
  simp only [Finset.coe_range, Set.mem_Iio] at hj hk
  unfold centeredIdx at hjk
  split_ifs at hjk with h2j h2k h2j h2k <;> omega

lemma centeredIdx_abs_le {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : j < L) :
    |(centeredIdx L j : ℝ)| ≤ (L : ℝ) / 2 := by
  unfold centeredIdx
  split_ifs with h2j
  · have h2jR : (2 : ℝ) * j ≤ L := by exact_mod_cast h2j
    rw [abs_of_nonneg (by exact_mod_cast Nat.cast_nonneg j)]
    push_cast
    push_cast at h2jR
    linarith
  · have hjR : (j : ℝ) < L := by exact_mod_cast hj
    have h2jlt : L < 2 * j := Nat.lt_of_not_ge h2j
    have h2jR : (L : ℝ) < 2 * (j : ℝ) := by exact_mod_cast h2jlt
    have hneg : (((j : ℤ) - (L : ℤ) : ℤ) : ℝ) ≤ 0 := by
      push_cast
      linarith
    rw [abs_of_nonpos hneg]
    push_cast
    linarith

lemma gridTheta_cos_centered {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : j < L) :
    Real.cos (gridTheta L j) = Real.cos
      (2 * Real.pi * (centeredIdx L j : ℝ) / (L : ℝ)) := by
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold gridTheta centeredIdx
  split_ifs with h2j
  · rfl
  · have hcalc : 2 * Real.pi * (j : ℝ) / (L : ℝ) =
        2 * Real.pi * (((j : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ) + 2 * Real.pi := by
      have hLcast : (((j : ℤ) - (L : ℤ) : ℤ) : ℝ) = (j : ℝ) - L := by push_cast; ring
      rw [hLcast]
      field_simp [hLne]
      ring
    rw [hcalc]
    simpa using Real.cos_add_int_mul_two_pi
      (2 * Real.pi * (((j : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) 1

lemma gridTheta_centered_abs_le_pi {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : j < L) :
    |2 * Real.pi * (centeredIdx L j : ℝ) / (L : ℝ)| ≤ Real.pi := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hc := centeredIdx_abs_le hL hj
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcalc : |2 * Real.pi * (centeredIdx L j : ℝ) / (L : ℝ)| =
      2 * Real.pi * |(centeredIdx L j : ℝ)| / (L : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpi, abs_of_pos hLpos]
  rw [hcalc]
  have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * Real.pi)
  calc
    2 * Real.pi * |(centeredIdx L j : ℝ)| / (L : ℝ) ≤
        2 * Real.pi * ((L : ℝ) / 2) / (L : ℝ) := by
      exact div_le_div_of_nonneg_right this hLpos.le
    _ = Real.pi := by field_simp [hLpos.ne']

lemma gridLambda_ge_centered {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : j < L) :
    16 * (centeredIdx L j : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤
      2 - 2 * Real.cos (gridTheta L j) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  let θ : ℝ := 2 * Real.pi * (centeredIdx L j : ℝ) / (L : ℝ)
  have hcos : Real.cos (gridTheta L j) = Real.cos θ := gridTheta_cos_centered hL hj
  have hθ : |θ| ≤ Real.pi := gridTheta_centered_abs_le_pi hL hj
  have hbound := Real.cos_le_one_sub_mul_cos_sq hθ
  rw [hcos]
  have hθsq : θ ^ 2 = 4 * Real.pi ^ 2 * (centeredIdx L j : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    dsimp [θ]
    field_simp [hLpos.ne']
    ring
  have hcoef : 2 / Real.pi ^ 2 * θ ^ 2 =
      8 * (centeredIdx L j : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [hθsq]
    field_simp [Real.pi_pos.ne', hLpos.ne']
    ring
  have hbound2 := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
  have hrew2 : 2 * (1 - 2 / Real.pi ^ 2 * θ ^ 2) =
      2 - 16 * (centeredIdx L j : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [hcoef]
    ring
  rw [hrew2] at hbound2
  linarith

lemma grid_sum_exp_le {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    (htL : (L : ℝ) ^ 2 ≤ t) :
    (∑ j ∈ Finset.range L,
      Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j)))) ≤
      1 + 4 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  let a : ℝ := 16 * t / (L : ℝ) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have hLpow : (4 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
      have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith [hLpos]
    have htL' := htL
    have hratio : (1 : ℝ) ≤ t / (L : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < (L : ℝ) ^ 2)]
      linarith
    have hmul : (16 : ℝ) ≤ 16 * (t / (L : ℝ) ^ 2) := by nlinarith
    have heq : 16 * (t / (L : ℝ) ^ 2) = 16 * t / (L : ℝ) ^ 2 := by ring
    linarith
  have hterm_le : ∀ j ∈ Finset.range L,
      Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) ≤
        Real.exp (-a * |(centeredIdx L j : ℝ)|) := by
    intro j hj
    have hjlt : j < L := Finset.mem_range.mp hj
    have hlam := gridLambda_ge_centered hLposN hjlt
    have hexp_le : t * (2 - 2 * Real.cos (gridTheta L j)) ≥
        a * (centeredIdx L j : ℝ) ^ 2 := by
      dsimp [a]
      have := mul_le_mul_of_nonneg_left hlam (le_of_lt ht)
      calc
        t * (2 - 2 * Real.cos (gridTheta L j)) ≥
            t * (16 * (centeredIdx L j : ℝ) ^ 2 / (L : ℝ) ^ 2) := this
        _ = 16 * t / (L : ℝ) ^ 2 * (centeredIdx L j : ℝ) ^ 2 := by ring
    have hmsq_abs : |(centeredIdx L j : ℝ)| ≤ (centeredIdx L j : ℝ) ^ 2 := by
      by_cases hc0 : centeredIdx L j = 0
      · simp [hc0]
      · have h1 : 1 ≤ |(centeredIdx L j : ℝ)| := by
          have hZ : (1 : ℤ) ≤ |centeredIdx L j| := Int.one_le_abs hc0
          have hcast : ((|centeredIdx L j| : ℤ) : ℝ) = |(centeredIdx L j : ℝ)| := Int.cast_abs
          rw [← hcast]
          exact_mod_cast hZ
        rw [← sq_abs]
        nlinarith [abs_nonneg (centeredIdx L j : ℝ)]
    apply Real.exp_le_exp.mpr
    have hleft : -t * (2 - 2 * Real.cos (gridTheta L j)) =
        -(t * (2 - 2 * Real.cos (gridTheta L j))) := by ring
    rw [hleft]
    have h2 : -(t * (2 - 2 * Real.cos (gridTheta L j))) ≤
        -a * (centeredIdx L j : ℝ) ^ 2 := by linarith
    have h3 : -a * (centeredIdx L j : ℝ) ^ 2 ≤ -a * |(centeredIdx L j : ℝ)| := by
      have := mul_le_mul_of_nonneg_left hmsq_abs (le_of_lt ha)
      nlinarith
    exact le_trans h2 h3
  have hsum_le_gate : (∑ j ∈ Finset.range L,
      Real.exp (-a * |(centeredIdx L j : ℝ)|)) ≤
      ∑' k : ℤ, Real.exp (-a * |(k : ℝ)|) := by
    have hginj := centeredIdx_injOn L
    have himg_eq : (∑ j ∈ Finset.range L,
        Real.exp (-a * |(centeredIdx L j : ℝ)|)) =
        ∑ k ∈ Finset.image (centeredIdx L) (Finset.range L),
          Real.exp (-a * |(k : ℝ)|) := by
      rw [Finset.sum_image]
      intro j hj k hk hjk
      exact centeredIdx_injOn L hj hk hjk
    rw [himg_eq]
    exact Summable.sum_le_tsum (Finset.image (centeredIdx L) (Finset.range L))
      (fun k hk => Real.exp_pos _ |>.le) (exp_neg_abs_summable_int ha)
  have hfull : (∑' k : ℤ, Real.exp (-a * |(k : ℝ)|)) ≤
      1 + 4 * Real.exp (-a) := by
    have hfull_eq : (∑' k : ℤ, Real.exp (-a * |(k : ℝ)|)) =
        1 + (∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-a * |(k : ℝ)|)) := by
      have hsum := exp_neg_abs_summable_int ha
      have h := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
      simpa [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero] using h
    rw [hfull_eq]
    have hle := tsum_int_nonzero_exp_neg_abs_le_exp ha1
    linarith
  have hsum_le_all : (∑ j ∈ Finset.range L,
      Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j)))) ≤
      ∑' k : ℤ, Real.exp (-a * |(k : ℝ)|) := by
    exact le_trans (Finset.sum_le_sum hterm_le) hsum_le_gate
  have hfinal := le_trans hsum_le_all hfull
  simpa [a] using hfinal

lemma heat1_gridTerm_norm (t : ℝ) (x : ℤ) (L j : ℕ) :
    ‖Fz t 0 (gridTheta L j : ℂ) *
        Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L j : ℂ)))‖ =
      Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) := by
  have h1 : ‖Fz t 0 (gridTheta L j : ℂ)‖ =
      Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) := by
    rw [Fz_zero_eq_ofReal]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.exp_pos _)
  have h2 : ‖Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L j : ℂ)))‖ = 1 := by
    have hz : -(Complex.I * (x : ℂ) * (gridTheta L j : ℂ)) =
        ((-( (x : ℝ) * gridTheta L j) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.norm_exp_ofReal_mul_I]
  rw [Complex.norm_mul, h1, h2, mul_one]

lemma heat1_gridTerm_zero (t : ℝ) (x : ℤ) (L : ℕ) :
    Fz t 0 (gridTheta L 0 : ℂ) *
        Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L 0 : ℂ))) = 1 := by
  have hθ : gridTheta L 0 = 0 := by
    unfold gridTheta
    simp
  have hF : Fz t 0 (0 : ℂ) = 1 := by
    have h := Fz_zero_eq_ofReal t 0
    simpa using h
  rw [hθ]
  simp [hF]

lemma heat1Cycle_sub_mean_abs_le {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    (htL : (L : ℝ) ^ 2 ≤ t) (x : ℤ) :
    |heat1Cycle t L x - 1 / (L : ℝ)| ≤
      4 / (L : ℝ) * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  let term : ℕ → ℂ := fun j =>
    Fz t 0 (gridTheta L j : ℂ) *
      Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L j : ℂ)))
  have hgrid := heat1Cycle_eq_grid t ht L hLposN x
  have hsumL : (∑ j ∈ Finset.range L, term j) =
      (L : ℂ) * (heat1Cycle t L x : ℂ) := hgrid.symm
  have hterm0 : term 0 = 1 := heat1_gridTerm_zero t x L
  have hsplit_sum : (∑ k ∈ Finset.range (L - 1), term (k + 1)) =
      (∑ j ∈ Finset.range L, term j) - 1 := by
    have h := Finset.sum_range_succ' term (L - 1)
    rw [show L - 1 + 1 = L by omega, hterm0] at h
    have h' : (∑ j ∈ Finset.range L, term j) =
        (∑ k ∈ Finset.range (L - 1), term (k + 1)) + 1 := h
    rw [h']
    ring
  have hnorm_rest : ‖(∑ j ∈ Finset.range L, term j) - 1‖ ≤
      4 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
    have hshift_norm : ‖(∑ j ∈ Finset.range L, term j) - 1‖ =
        ‖∑ k ∈ Finset.range (L - 1), term (k + 1)‖ := by
      rw [← hsplit_sum]
    rw [hshift_norm]
    calc
      ‖∑ k ∈ Finset.range (L - 1), term (k + 1)‖ ≤
          ∑ k ∈ Finset.range (L - 1), ‖term (k + 1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range L,
            Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) - 1 := by
        have hnorm_fun : ∀ j, ‖term j‖ =
            Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) := by
          intro j
          exact heat1_gridTerm_norm t x L j
        have hsplit_sum' : (∑ k ∈ Finset.range (L - 1), term (k + 1)) +
            term 0 = ∑ j ∈ Finset.range L, term j := by
          have h := Finset.sum_range_succ' term (L - 1)
          rw [show L - 1 + 1 = L by omega] at h
          exact h.symm
        have hnorm_split : (∑ k ∈ Finset.range (L - 1), ‖term (k + 1)‖) + 1 =
            ∑ j ∈ Finset.range L,
              Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j))) := by
          have h := Finset.sum_range_succ' (fun j => ‖term j‖) (L - 1)
          rw [show L - 1 + 1 = L by omega] at h
          have h0 : ‖term 0‖ = 1 := by rw [hterm0]; simp
          rw [h0] at h
          rw [← h]
          apply Finset.sum_congr rfl
          intro j hj
          exact hnorm_fun j
        linarith
      _ ≤ 4 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
        have hsum := grid_sum_exp_le ht hL htL
        have h0 : Real.exp (-t * (2 - 2 * Real.cos (gridTheta L 0))) = 1 := by
          have hθ : gridTheta L 0 = 0 := by unfold gridTheta; simp
          rw [hθ]; simp
        have hsplit_range := Finset.sum_range_succ' (fun j =>
            Real.exp (-t * (2 - 2 * Real.cos (gridTheta L j)))) (L - 1)
        rw [show L - 1 + 1 = L by omega, h0] at hsplit_range
        linarith
  have hcomplex_real : ‖((L : ℂ) * (heat1Cycle t L x : ℂ)) - 1‖ ≤
      4 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
    rw [← hsumL]
    exact hnorm_rest
  have hreal_norm : |(L : ℝ) * heat1Cycle t L x - 1| =
      ‖((L : ℂ) * (heat1Cycle t L x : ℂ)) - 1‖ := by
    have hcast : ((L : ℂ) * (heat1Cycle t L x : ℂ)) - 1 =
        (((L : ℝ) * heat1Cycle t L x - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hreal_bound : |(L : ℝ) * heat1Cycle t L x - 1| ≤
      4 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by
    rw [hreal_norm]
    exact hcomplex_real
  have hdiv : heat1Cycle t L x - 1 / (L : ℝ) =
      ((L : ℝ) * heat1Cycle t L x - 1) / (L : ℝ) := by
    field_simp [hLne]
  rw [hdiv, abs_div, abs_of_pos hLpos]
  calc
    |(L : ℝ) * heat1Cycle t L x - 1| / (L : ℝ) ≤
        (4 * Real.exp (-(16 * t / (L : ℝ) ^ 2))) / (L : ℝ) :=
      div_le_div_of_nonneg_right hreal_bound hLpos.le
    _ = 4 / (L : ℝ) * Real.exp (-(16 * t / (L : ℝ) ^ 2)) := by ring

lemma heat1_abs_le_inv_sqrt_of_box {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : ℤ} (hx : |(x : ℝ)| ≤ (L : ℝ) / 4) (htlow : (L : ℝ) / 8 ≤ t) :
    |heat1 t x| ≤ 1 / Real.sqrt t := by
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have h4t : |(x : ℝ)| ≤ 4 * t := by nlinarith
  have h := heat1_abs_le_gauss_z t ht x h4t
  have hsq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
  have hden : 0 ≤ 8 * t := by positivity
  have hexp_arg : -((x : ℝ) ^ 2) / (8 * t) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) hden
  have hexp : Real.exp (-((x : ℝ) ^ 2) / (8 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_arg
  have hsqrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc
    |heat1 t x| ≤ Real.exp (-((x : ℝ) ^ 2) / (8 * t)) / Real.sqrt t := h
    _ ≤ 1 / Real.sqrt t := div_le_div_of_nonneg_right hexp hsqrt

lemma heat1Cycle_abs_le_inv_sqrt {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : ℤ} (hx : |(x : ℝ)| ≤ (L : ℝ) / 4)
    (htlow : (L : ℝ) / 8 ≤ t) (hthigh : t ≤ (L : ℝ) ^ 2) :
    |heat1Cycle t L x| ≤ 140 / Real.sqrt t := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hH := heat1_abs_le_inv_sqrt_of_box ht hL hx htlow
  have himg := heat1Image_abs_le ht hL hx
  have hcycle_eq := heat1Image_eq_cycle_sub t ht L hLposN x
  have hcycle_abs : |heat1Cycle t L x| ≤ |heat1 t x| + |heat1Image t L x| := by
    rw [hcycle_eq]
    exact abs_add_le _ _
  -- bound the sqrt term in himg
  have hsqrt_term : Real.sqrt t / (L : ℝ) ^ 2 ≤ 1 / Real.sqrt t := by
    rw [div_le_div_iff₀ (by positivity : 0 < (L : ℝ) ^ 2) hsqrt_pos]
    rw [one_mul, Real.mul_self_sqrt ht.le]
    exact hthigh
  have hterm1 : 256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) ≤
      (256 / 9 : ℝ) * (1 / Real.sqrt t) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_term (by norm_num : (0 : ℝ) ≤ 256 / 9)
    calc
      256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) =
          (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) := by ring
      _ ≤ (256 / 9 : ℝ) * (1 / Real.sqrt t) := hmul
  -- bound the exponential term in himg
  have ha2 : 1 ≤ imageA2 L := by
    dsimp [imageA2]
    nlinarith
  have ha2pos : 0 < imageA2 L := by linarith
  have hexp_small := exp_neg_le_two_div_sq ha2pos
  have hL2_inv : 1 / (L : ℝ) ^ 2 ≤ 1 / Real.sqrt t := by
    rw [div_le_div_iff₀ (by positivity : 0 < (L : ℝ) ^ 2) hsqrt_pos]
    simp only [one_mul]
    have hsqrt_le_L : Real.sqrt t ≤ L := by
      have h := Real.sqrt_le_sqrt hthigh
      rwa [Real.sqrt_sq hLpos.le] at h
    have hL_le_L2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      nlinarith [hL4, hLpos]
    linarith
  have hexp_term : 4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) ≤
      (8192 / 81 : ℝ) * (1 / Real.sqrt t) := by
    have hcalc_a2 : imageA2 L = (9 / 32 : ℝ) * (L : ℝ) := by
      dsimp [imageA2]
      ring
    have hbound_exp : Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) ≤
        (2048 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
      have harg : -(9 / 32 : ℝ) * (L : ℝ) = -(imageA2 L) := by
        rw [hcalc_a2]; ring
      rw [harg]
      calc
        Real.exp (-(imageA2 L)) ≤ 2 / (imageA2 L) ^ 2 := hexp_small
        _ = (2048 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
          rw [hcalc_a2]
          field_simp [hLpos.ne']
          norm_num
    have hmul := mul_le_mul_of_nonneg_left hL2_inv (by norm_num : (0 : ℝ) ≤ 2048 / 81)
    have hmul2 := mul_le_mul_of_nonneg_left hbound_exp (by norm_num : (0 : ℝ) ≤ 4)
    have hstep : 4 * ((2048 / 81 : ℝ) * (1 / (L : ℝ) ^ 2)) ≤
        4 * ((2048 / 81 : ℝ) * (1 / Real.sqrt t)) := by
      gcongr
    have hconst : 4 * ((2048 / 81 : ℝ) * (1 / Real.sqrt t)) =
        (8192 / 81 : ℝ) * (1 / Real.sqrt t) := by ring
    linarith
  have hsum_bound : |heat1Cycle t L x| ≤
      (1 + 256 / 9 + 8192 / 81 : ℝ) * (1 / Real.sqrt t) := by
    have hsum := add_le_add hcycle_abs himg
    -- hsum: |hC| ≤ |H| + (sqrtterm + expterm)
    have hbound := add_le_add hH (add_le_add hterm1 hexp_term)
    -- hbound: |H| + (sqrtterm+expterm) ≤ 1/√t + (256/9... + 8192/81...)
    calc
      |heat1Cycle t L x| ≤ |heat1 t x| + |heat1Image t L x| := hcycle_abs
      _ ≤ |heat1 t x| +
          ((256 / 9 : ℝ) * (1 / Real.sqrt t) +
            (8192 / 81 : ℝ) * (1 / Real.sqrt t)) := by
        gcongr
        exact le_trans himg (add_le_add hterm1 hexp_term)
      _ ≤ (1 + 256 / 9 + 8192 / 81 : ℝ) * (1 / Real.sqrt t) := by
        have hH' : |heat1 t x| ≤ 1 * (1 / Real.sqrt t) := by simpa using hH
        nlinarith
  have hconst_le : (1 + 256 / 9 + 8192 / 81 : ℝ) ≤ 140 := by norm_num
  have hinv_nonneg : 0 ≤ 1 / Real.sqrt t := by positivity
  calc
    |heat1Cycle t L x| ≤ (1 + 256 / 9 + 8192 / 81 : ℝ) * (1 / Real.sqrt t) := hsum_bound
    _ ≤ 140 * (1 / Real.sqrt t) := by
      exact mul_le_mul_of_nonneg_right hconst_le hinv_nonneg
    _ = 140 / Real.sqrt t := by ring

noncomputable def torusHeat (t : ℝ) (L : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin 3, heat1Cycle t L (x i)

noncomputable def torusHeat0 (t : ℝ) (L : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  torusHeat t L x - 1 / (L : ℝ) ^ 3

noncomputable def torusGreen (L : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), torusHeat0 t L x

lemma torusHeat_eq_prod3 (t : ℝ) (L : ℕ) (x : Fin 3 → ℤ) :
    torusHeat t L x =
      heat1Cycle t L (x 0) * heat1Cycle t L (x 1) * heat1Cycle t L (x 2) := by
  unfold torusHeat
  rw [Fin.prod_univ_three]

lemma heat3_eq_prod3 (t : ℝ) (x : Fin 3 → ℤ) :
    heat3 t x =
      heat1 t (x 0) * heat1 t (x 1) * heat1 t (x 2) := by
  unfold heat3
  rw [Fin.prod_univ_three]

lemma prod3_sub_prod3 (a b c a' b' c' : ℝ) :
    a * b * c - a' * b' * c' =
      (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by
  ring

lemma torus_diff_bound_small {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : Fin 3 → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4)
    (htsmall : t ≤ (L : ℝ) / 8) :
    |torusHeat0 t L x - heat3 t x| ≤
      300 * Real.exp (-(imageA2 L)) + 1 / (L : ℝ) ^ 3 := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha2 : 1 ≤ imageA2 L := by
    dsimp [imageA2]
    nlinarith
  have ha2pos : 0 < imageA2 L := by linarith
  have htsmall2 : t < 3 * (L : ℝ) / 16 := by nlinarith
  have himg_i : ∀ i : Fin 3,
      |heat1Image t L (x i)| ≤ 4 * Real.exp (-(imageA2 L)) := by
    intro i
    exact heat1Image_abs_le_small ht hL (hx i) htsmall2
  have hH_i : ∀ i : Fin 3, |heat1 t (x i)| ≤ 1 := by
    intro i
    exact heat1_abs_le_one t ht.le (x i)
  have hC_i : ∀ i : Fin 3, |heat1Cycle t L (x i)| ≤ 5 := by
    intro i
    have heq := heat1Image_eq_cycle_sub t ht L hLposN (x i)
    have htri : |heat1Cycle t L (x i)| ≤
        |heat1 t (x i)| + |heat1Image t L (x i)| := by
      rw [heq]; exact abs_add_le _ _
    have hexp_le_one : Real.exp (-(imageA2 L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have himg4 : |heat1Image t L (x i)| ≤ 4 := by
      have := himg_i i
      nlinarith
    linarith [hH_i i]
  have hdiff_i : ∀ i : Fin 3,
      |heat1Cycle t L (x i) - heat1 t (x i)| ≤ 4 * Real.exp (-(imageA2 L)) := by
    intro i
    have heq := heat1Image_eq_cycle_sub t ht L hLposN (x i)
    have : heat1Cycle t L (x i) - heat1 t (x i) = heat1Image t L (x i) := by
      rw [heq]; ring
    rw [this]
    exact himg_i i
  have hprod_diff : |torusHeat t L x - heat3 t x| ≤
      300 * Real.exp (-(imageA2 L)) := by
    rw [torusHeat_eq_prod3, heat3_eq_prod3]
    set a := heat1Cycle t L (x 0)
    set b := heat1Cycle t L (x 1)
    set c := heat1Cycle t L (x 2)
    set a' := heat1 t (x 0)
    set b' := heat1 t (x 1)
    set c' := heat1 t (x 2)
    have htel := prod3_sub_prod3 a b c a' b' c'
    have h1 : |(a - a') * b * c| ≤
        (4 * Real.exp (-(imageA2 L))) * 5 * 5 := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact hdiff_i 0
      · exact hC_i 1
      · exact hC_i 2
    have h2 : |a' * (b - b') * c| ≤
        1 * (4 * Real.exp (-(imageA2 L))) * 5 := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact hH_i 0
      · exact hdiff_i 1
      · exact hC_i 2
    have h3 : |a' * b' * (c - c')| ≤
        1 * 1 * (4 * Real.exp (-(imageA2 L))) := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact hH_i 0
      · exact hH_i 1
      · exact hdiff_i 2
    rw [htel]
    rw [show (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') =
        (a - a') * b * c + (a' * (b - b') * c + a' * b' * (c - c')) by ring]
    have htri := abs_add_le ((a - a') * b * c)
      (a' * (b - b') * c + a' * b' * (c - c'))
    have htri2 := abs_add_le (a' * (b - b') * c) (a' * b' * (c - c'))
    have hnonneg : 0 ≤ Real.exp (-(imageA2 L)) := Real.exp_pos _ |>.le
    have h1' : |(a - a') * b * c| ≤ 100 * Real.exp (-(imageA2 L)) := by
      calc
        |(a - a') * b * c| ≤ (4 * Real.exp (-(imageA2 L))) * 5 * 5 := h1
        _ = 100 * Real.exp (-(imageA2 L)) := by ring
    have h2' : |a' * (b - b') * c| ≤ 20 * Real.exp (-(imageA2 L)) := by
      calc
        |a' * (b - b') * c| ≤ 1 * (4 * Real.exp (-(imageA2 L))) * 5 := h2
        _ = 20 * Real.exp (-(imageA2 L)) := by ring
    have h3' : |a' * b' * (c - c')| ≤ 4 * Real.exp (-(imageA2 L)) := by
      calc
        |a' * b' * (c - c')| ≤ 1 * 1 * (4 * Real.exp (-(imageA2 L))) := h3
        _ = 4 * Real.exp (-(imageA2 L)) := by ring
    calc
      |(a - a') * b * c + (a' * (b - b') * c + a' * b' * (c - c'))| ≤
          |(a - a') * b * c| +
            |a' * (b - b') * c + a' * b' * (c - c')| := htri
      _ ≤ |(a - a') * b * c| +
            (|a' * (b - b') * c| + |a' * b' * (c - c')|) := by linarith [htri2]
      _ ≤ 100 * Real.exp (-(imageA2 L)) +
            (20 * Real.exp (-(imageA2 L)) + 4 * Real.exp (-(imageA2 L))) := by
        linarith [h1', h2', h3']
      _ ≤ 300 * Real.exp (-(imageA2 L)) := by linarith [hnonneg]
  unfold torusHeat0
  have hmean : |1 / (L : ℝ) ^ 3| = 1 / (L : ℝ) ^ 3 := by
    rw [abs_of_pos (by positivity)]
  calc
    |(torusHeat t L x - 1 / (L : ℝ) ^ 3) - heat3 t x| =
        |(torusHeat t L x - heat3 t x) - 1 / (L : ℝ) ^ 3| := by ring_nf
    _ ≤ |torusHeat t L x - heat3 t x| + |1 / (L : ℝ) ^ 3| := abs_sub _ _
    _ ≤ 300 * Real.exp (-(imageA2 L)) + 1 / (L : ℝ) ^ 3 := by
      rw [hmean]; linarith

noncomputable def torusMidCoeff : ℝ :=
  3 * 19600 * ((256 / 9 : ℝ) + (8192 / 81 : ℝ))

lemma four_exp_imageA2_le {L : ℕ} (hL : 4 ≤ L) :
    4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) ≤
      8192 / (81 * (L : ℝ) ^ 2) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha2 : 1 ≤ imageA2 L := by
    dsimp [imageA2]
    nlinarith
  have ha2pos : 0 < imageA2 L := by linarith
  have hcalc_a2 : imageA2 L = (9 / 32 : ℝ) * (L : ℝ) := by
    dsimp [imageA2]
    ring
  have harg : -(9 / 32 : ℝ) * (L : ℝ) = -(imageA2 L) := by
    rw [hcalc_a2]; ring
  have hexp := exp_neg_le_two_div_sq ha2pos
  have hmul := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 4)
  rw [← harg] at hmul
  calc
    4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) ≤
        4 * (2 / (imageA2 L) ^ 2) := hmul
    _ = 8192 / (81 * (L : ℝ) ^ 2) := by
      rw [hcalc_a2]
      field_simp [hLpos.ne']
      norm_num

lemma heat1Image_abs_le_mid {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L) {x : ℤ}
    (hx : |(x : ℝ)| ≤ (L : ℝ) / 4) (hthigh : t ≤ (L : ℝ) ^ 2) :
    |heat1Image t L x| ≤
      (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) +
        (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hbase := heat1Image_abs_le ht hL hx
  have hexp := four_exp_imageA2_le hL
  have hrew : 256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) =
      (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) := by ring
  have hrew2 : 4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) =
      4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := rfl
  have hexp2 : 4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) ≤
      (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
    have h := hexp
    have hden : (L : ℝ) ^ 2 ≠ 0 := by positivity
    have heq : 8192 / (81 * (L : ℝ) ^ 2) =
        (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
      field_simp [hden]
    rw [heq] at h
    exact h
  calc
    |heat1Image t L x| ≤
        256 * Real.sqrt t / (9 * (L : ℝ) ^ 2) +
          4 * Real.exp (-(9 / 32 : ℝ) * (L : ℝ)) := hbase
    _ ≤ (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) +
        (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
      rw [hrew]
      linarith

lemma torus_diff_bound_mid {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : Fin 3 → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4)
    (htlow : (L : ℝ) / 8 ≤ t) (hthigh : t ≤ (L : ℝ) ^ 2) :
    |torusHeat0 t L x - heat3 t x| ≤
      torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
        1 / ((L : ℝ) ^ 2 * t)) + 1 / (L : ℝ) ^ 3 := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hC_i : ∀ i : Fin 3, |heat1Cycle t L (x i)| ≤ 140 / Real.sqrt t := by
    intro i
    exact heat1Cycle_abs_le_inv_sqrt ht hL (hx i) htlow hthigh
  have hH_i : ∀ i : Fin 3, |heat1 t (x i)| ≤ 1 / Real.sqrt t := by
    intro i
    exact heat1_abs_le_inv_sqrt_of_box ht hL (hx i) htlow
  have himg_i : ∀ i : Fin 3,
      |heat1Cycle t L (x i) - heat1 t (x i)| ≤
        (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) +
          (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2) := by
    intro i
    have heq := heat1Image_eq_cycle_sub t ht L hLposN (x i)
    have hdiff : heat1Cycle t L (x i) - heat1 t (x i) = heat1Image t L (x i) := by
      rw [heq]; ring
    rw [hdiff]
    exact heat1Image_abs_le_mid ht hL (hx i) hthigh
  let Emax := (256 / 9 : ℝ) * (Real.sqrt t / (L : ℝ) ^ 2) +
    (8192 / 81 : ℝ) * (1 / (L : ℝ) ^ 2)
  have hEmax_nonneg : 0 ≤ Emax := by
    dsimp [Emax]; positivity
  have hC_nonneg : 0 ≤ 140 / Real.sqrt t := by positivity
  have hH_factor_le_C : ∀ i : Fin 3,
      1 / Real.sqrt t ≤ 140 / Real.sqrt t := by
    intro i
    gcongr
    norm_num
  have hprod_diff : |torusHeat t L x - heat3 t x| ≤
      3 * Emax * (140 / Real.sqrt t) ^ 2 := by
    rw [torusHeat_eq_prod3, heat3_eq_prod3]
    set a := heat1Cycle t L (x 0)
    set b := heat1Cycle t L (x 1)
    set c := heat1Cycle t L (x 2)
    set a' := heat1 t (x 0)
    set b' := heat1 t (x 1)
    set c' := heat1 t (x 2)
    have htel := prod3_sub_prod3 a b c a' b' c'
    rw [htel]
    rw [show (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') =
        (a - a') * b * c + (a' * (b - b') * c + a' * b' * (c - c')) by ring]
    have h1 : |(a - a') * b * c| ≤ Emax * (140 / Real.sqrt t) ^ 2 := by
      have hb : |b| ≤ 140 / Real.sqrt t := hC_i 1
      have hc : |c| ≤ 140 / Real.sqrt t := hC_i 2
      have ha : |a - a'| ≤ Emax := himg_i 0
      have hbc : |b| * |c| ≤ (140 / Real.sqrt t) * (140 / Real.sqrt t) :=
        mul_le_mul hb hc (abs_nonneg c) hC_nonneg
      have hbc2 : |b| * |c| ≤ (140 / Real.sqrt t) ^ 2 := by
        rw [sq]
        exact hbc
      calc
        |(a - a') * b * c| = |a - a'| * (|b| * |c|) := by
          rw [mul_assoc, abs_mul, abs_mul]
        _ ≤ Emax * (140 / Real.sqrt t) ^ 2 :=
          mul_le_mul ha hbc2 (by positivity) hEmax_nonneg
    have h2 : |a' * (b - b') * c| ≤ Emax * (140 / Real.sqrt t) ^ 2 := by
      have ha' : |a'| ≤ 1 / Real.sqrt t := hH_i 0
      have hc : |c| ≤ 140 / Real.sqrt t := hC_i 2
      have hb : |b - b'| ≤ Emax := himg_i 1
      have haC : |a'| ≤ 140 / Real.sqrt t :=
        le_trans ha' (hH_factor_le_C 0)
      have hac : |a'| * |c| ≤ (140 / Real.sqrt t) * (140 / Real.sqrt t) :=
        mul_le_mul haC hc (abs_nonneg c) hC_nonneg
      have hac2 : |a'| * |c| ≤ (140 / Real.sqrt t) ^ 2 := by
        rw [sq]; exact hac
      calc
        |a' * (b - b') * c| = (|a'| * |c|) * |b - b'| := by
          rw [mul_assoc, abs_mul, abs_mul, mul_assoc, mul_comm |c|]
        _ = |b - b'| * (|a'| * |c|) := by ring
        _ ≤ Emax * (140 / Real.sqrt t) ^ 2 :=
          mul_le_mul hb hac2 (by positivity) hEmax_nonneg
    have h3 : |a' * b' * (c - c')| ≤ Emax * (140 / Real.sqrt t) ^ 2 := by
      have ha' : |a'| ≤ 1 / Real.sqrt t := hH_i 0
      have hb' : |b'| ≤ 1 / Real.sqrt t := hH_i 1
      have hc : |c - c'| ≤ Emax := himg_i 2
      have haC : |a'| ≤ 140 / Real.sqrt t := le_trans ha' (hH_factor_le_C 0)
      have hbC : |b'| ≤ 140 / Real.sqrt t := le_trans hb' (hH_factor_le_C 1)
      have hab : |a'| * |b'| ≤ (140 / Real.sqrt t) * (140 / Real.sqrt t) :=
        mul_le_mul haC hbC (abs_nonneg b') hC_nonneg
      have hab2 : |a'| * |b'| ≤ (140 / Real.sqrt t) ^ 2 := by rw [sq]; exact hab
      calc
        |a' * b' * (c - c')| = (|a'| * |b'|) * |c - c'| := by
          rw [abs_mul, abs_mul]
        _ = |c - c'| * (|a'| * |b'|) := by ring
        _ ≤ Emax * (140 / Real.sqrt t) ^ 2 :=
          mul_le_mul hc hab2 (by positivity) hEmax_nonneg
    have htri := abs_add_le ((a - a') * b * c)
      (a' * (b - b') * c + a' * b' * (c - c'))
    have htri2 := abs_add_le (a' * (b - b') * c) (a' * b' * (c - c'))
    have hterm : |(a - a') * b * c + (a' * (b - b') * c + a' * b' * (c - c'))| ≤
        Emax * (140 / Real.sqrt t) ^ 2 +
          (Emax * (140 / Real.sqrt t) ^ 2 + Emax * (140 / Real.sqrt t) ^ 2) := by
      calc
        _ ≤ |(a - a') * b * c| +
            |a' * (b - b') * c + a' * b' * (c - c')| := htri
        _ ≤ |(a - a') * b * c| +
            (|a' * (b - b') * c| + |a' * b' * (c - c')|) := by linarith [htri2]
        _ ≤ Emax * (140 / Real.sqrt t) ^ 2 +
            (Emax * (140 / Real.sqrt t) ^ 2 +
              Emax * (140 / Real.sqrt t) ^ 2) := by linarith [h1, h2, h3]
    calc
      _ ≤ Emax * (140 / Real.sqrt t) ^ 2 +
            (Emax * (140 / Real.sqrt t) ^ 2 +
              Emax * (140 / Real.sqrt t) ^ 2) := hterm
      _ = 3 * Emax * (140 / Real.sqrt t) ^ 2 := by ring
  have hCmax_sq : (140 / Real.sqrt t) ^ 2 = 19600 / t := by
    rw [div_pow, Real.sq_sqrt ht.le]
    norm_num
  have hprod_bound : |torusHeat t L x - heat3 t x| ≤
      torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
        1 / ((L : ℝ) ^ 2 * t)) := by
    have hEmax_eq : Emax =
        (256 / 9 : ℝ) * Real.sqrt t / (L : ℝ) ^ 2 +
          (8192 / 81 : ℝ) / (L : ℝ) ^ 2 := by
      dsimp [Emax]
      ring
    have h3term : 3 * Emax * (140 / Real.sqrt t) ^ 2 =
        (3 * 19600 * (256 / 9) : ℝ) / ((L : ℝ) ^ 2 * Real.sqrt t) +
          (3 * 19600 * (8192 / 81) : ℝ) / ((L : ℝ) ^ 2 * t) := by
      rw [hCmax_sq]
      dsimp [Emax]
      field_simp [hLpos.ne', hsqrt_pos.ne', ht.ne']
      ring_nf
      rw [Real.sq_sqrt ht.le]
    have hcoeffA : 3 * 19600 * (256 / 9 : ℝ) ≤ torusMidCoeff := by
      dsimp [torusMidCoeff]
      have : (0 : ℝ) ≤ 3 * 19600 := by norm_num
      nlinarith [show (0 : ℝ) ≤ 8192 / 81 by norm_num]
    have hcoeffB : 3 * 19600 * (8192 / 81 : ℝ) ≤ torusMidCoeff := by
      dsimp [torusMidCoeff]
      have : (0 : ℝ) ≤ 3 * 19600 := by norm_num
      nlinarith [show (0 : ℝ) ≤ 256 / 9 by norm_num]
    have hpos1 : 0 ≤ 1 / ((L : ℝ) ^ 2 * Real.sqrt t) := by positivity
    have hpos2 : 0 ≤ 1 / ((L : ℝ) ^ 2 * t) := by positivity
    calc
      |torusHeat t L x - heat3 t x| ≤ 3 * Emax * (140 / Real.sqrt t) ^ 2 := hprod_diff
      _ = (3 * 19600 * (256 / 9) : ℝ) / ((L : ℝ) ^ 2 * Real.sqrt t) +
          (3 * 19600 * (8192 / 81) : ℝ) / ((L : ℝ) ^ 2 * t) := h3term
      _ ≤ torusMidCoeff / ((L : ℝ) ^ 2 * Real.sqrt t) +
          torusMidCoeff / ((L : ℝ) ^ 2 * t) := by
        gcongr
      _ = torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
          1 / ((L : ℝ) ^ 2 * t)) := by ring
  unfold torusHeat0
  have hmean : |1 / (L : ℝ) ^ 3| = 1 / (L : ℝ) ^ 3 := by
    rw [abs_of_pos (by positivity)]
  calc
    |(torusHeat t L x - 1 / (L : ℝ) ^ 3) - heat3 t x| =
        |(torusHeat t L x - heat3 t x) - 1 / (L : ℝ) ^ 3| := by ring_nf
    _ ≤ |torusHeat t L x - heat3 t x| + |1 / (L : ℝ) ^ 3| := abs_sub _ _
    _ ≤ torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
          1 / ((L : ℝ) ^ 2 * t)) + 1 / (L : ℝ) ^ 3 := by
      rw [hmean]; linarith [hprod_bound]

lemma inv_sqrt_cube_eq_rpow {t : ℝ} (ht : 0 < t) :
    (1 / Real.sqrt t) ^ 3 = t ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow]
  rw [show (1 / t ^ (1 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) by
    rw [Real.rpow_neg ht.le, one_div]]
  rw [← Real.rpow_natCast (x := t ^ (-(1 / 2 : ℝ))) (n := 3)]
  rw [← Real.rpow_mul ht.le]
  congr 1
  norm_num

lemma torus_diff_bound_large {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : Fin 3 → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4)
    (htlow : (L : ℝ) ^ 2 ≤ t) :
    |torusHeat0 t L x - heat3 t x| ≤
      300 / (L : ℝ) ^ 3 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) +
        t ^ (-(3 / 2 : ℝ)) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht_ge_L8 : (L : ℝ) / 8 ≤ t := by
    nlinarith [hL4, hLpos, htlow]
  let a : ℝ := 16 * t / (L : ℝ) ^ 2
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hexp_le_one : Real.exp (-a) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hsub_i : ∀ i : Fin 3,
      |heat1Cycle t L (x i) - 1 / (L : ℝ)| ≤ 4 / (L : ℝ) * Real.exp (-a) := by
    intro i
    exact heat1Cycle_sub_mean_abs_le ht hL htlow (x i)
  have hC_i : ∀ i : Fin 3, |heat1Cycle t L (x i)| ≤ 5 / (L : ℝ) := by
    intro i
    have h := hsub_i i
    have hu : |1 / (L : ℝ)| = 1 / (L : ℝ) := by rw [abs_of_pos (by positivity)]
    have h1 : |heat1Cycle t L (x i)| ≤
        |heat1Cycle t L (x i) - 1 / (L : ℝ)| + 1 / (L : ℝ) := by
      have htri := abs_add_le (heat1Cycle t L (x i) - 1 / (L : ℝ)) (1 / (L : ℝ))
      have heq : (heat1Cycle t L (x i) - 1 / (L : ℝ)) + 1 / (L : ℝ) =
          heat1Cycle t L (x i) := by ring
      rw [heq, hu] at htri
      exact htri
    have hmul : 4 / (L : ℝ) * Real.exp (-a) ≤ 4 / (L : ℝ) := by
      have : 0 ≤ 4 / (L : ℝ) := by positivity
      nlinarith [hexp_le_one, this]
    have hconst : (4 : ℝ) / (L : ℝ) + 1 / (L : ℝ) = 5 / (L : ℝ) := by ring
    linarith
  have hH_i : ∀ i : Fin 3, |heat1 t (x i)| ≤ 1 / Real.sqrt t := by
    intro i
    exact heat1_abs_le_inv_sqrt_of_box ht hL (hx i) ht_ge_L8
  have hprod_diff : |torusHeat t L x - 1 / (L : ℝ) ^ 3| ≤
      124 / (L : ℝ) ^ 3 * Real.exp (-a) := by
    have hprod_eq : torusHeat t L x = heat1Cycle t L (x 0) *
        heat1Cycle t L (x 1) * heat1Cycle t L (x 2) := torusHeat_eq_prod3 t L x
    -- telescoping with constant u
    let u : ℝ := 1 / (L : ℝ)
    let A := heat1Cycle t L (x 0)
    let B := heat1Cycle t L (x 1)
    let C := heat1Cycle t L (x 2)
    have htel : A * B * C - u ^ 3 =
        (A - u) * B * C + u * (B - u) * C + u * u * (C - u) := by ring
    have hAerr : |A - u| ≤ 4 / (L : ℝ) * Real.exp (-a) := by
      dsimp [A, u]
      exact hsub_i 0
    have hBerr : |B - u| ≤ 4 / (L : ℝ) * Real.exp (-a) := by
      dsimp [B, u]
      exact hsub_i 1
    have hCerr : |C - u| ≤ 4 / (L : ℝ) * Real.exp (-a) := by
      dsimp [C, u]
      exact hsub_i 2
    have hAb : |A| ≤ 5 / (L : ℝ) := by dsimp [A]; exact hC_i 0
    have hBb : |B| ≤ 5 / (L : ℝ) := by dsimp [B]; exact hC_i 1
    have hCb : |C| ≤ 5 / (L : ℝ) := by dsimp [C]; exact hC_i 2
    have hu_b : |u| = 1 / (L : ℝ) := by
      dsimp [u]; rw [abs_of_pos (by positivity)]
    have h1 : |(A - u) * B * C| ≤
        (4 / (L : ℝ) * Real.exp (-a)) * (5 / (L : ℝ)) * (5 / (L : ℝ)) := by
      rw [abs_mul, abs_mul]
      gcongr
    have h2 : |u * (B - u) * C| ≤
        (1 / (L : ℝ)) * (4 / (L : ℝ) * Real.exp (-a)) * (5 / (L : ℝ)) := by
      rw [abs_mul, abs_mul, hu_b]
      gcongr
    have h3 : |u * u * (C - u)| ≤
        (1 / (L : ℝ)) * (1 / (L : ℝ)) * (4 / (L : ℝ) * Real.exp (-a)) := by
      rw [abs_mul, abs_mul, hu_b]
      gcongr
    have h1' : |(A - u) * B * C| ≤ 100 / (L : ℝ) ^ 3 * Real.exp (-a) := by
      calc
        |(A - u) * B * C| ≤
            (4 / (L : ℝ) * Real.exp (-a)) * (5 / (L : ℝ)) * (5 / (L : ℝ)) := h1
        _ = 100 / (L : ℝ) ^ 3 * Real.exp (-a) := by
          field_simp [hLpos.ne']
          ring
    have h2' : |u * (B - u) * C| ≤ 20 / (L : ℝ) ^ 3 * Real.exp (-a) := by
      calc
        |u * (B - u) * C| ≤
            (1 / (L : ℝ)) * (4 / (L : ℝ) * Real.exp (-a)) * (5 / (L : ℝ)) := h2
        _ = 20 / (L : ℝ) ^ 3 * Real.exp (-a) := by
          field_simp [hLpos.ne']
          ring
    have h3' : |u * u * (C - u)| ≤ 4 / (L : ℝ) ^ 3 * Real.exp (-a) := by
      calc
        |u * u * (C - u)| ≤
            (1 / (L : ℝ)) * (1 / (L : ℝ)) * (4 / (L : ℝ) * Real.exp (-a)) := h3
        _ = 4 / (L : ℝ) ^ 3 * Real.exp (-a) := by
          field_simp [hLpos.ne']
    have htelA : A * B * C - u ^ 3 =
        (A - u) * B * C + (u * (B - u) * C + u * u * (C - u)) := by
      rw [← add_assoc]; exact htel
    have htri := abs_add_le ((A - u) * B * C)
      (u * (B - u) * C + u * u * (C - u))
    have htri2 := abs_add_le (u * (B - u) * C) (u * u * (C - u))
    have hnonneg : 0 ≤ Real.exp (-a) := Real.exp_pos _ |>.le
    calc
      |torusHeat t L x - 1 / (L : ℝ) ^ 3| =
          |A * B * C - u ^ 3| := by
        rw [hprod_eq]
        dsimp [A, B, C, u]
        ring
      _ = |(A - u) * B * C + (u * (B - u) * C + u * u * (C - u))| := by
        rw [htelA]
      _ ≤ |(A - u) * B * C| +
            |u * (B - u) * C + u * u * (C - u)| := htri
      _ ≤ |(A - u) * B * C| +
            (|u * (B - u) * C| + |u * u * (C - u)|) := by linarith [htri2]
      _ ≤ 100 / (L : ℝ) ^ 3 * Real.exp (-a) +
            (20 / (L : ℝ) ^ 3 * Real.exp (-a) +
              4 / (L : ℝ) ^ 3 * Real.exp (-a)) := by linarith [h1', h2', h3']
      _ = 124 / (L : ℝ) ^ 3 * Real.exp (-a) := by ring
  have hheat3 : |heat3 t x| ≤ t ^ (-(3 / 2 : ℝ)) := by
    rw [heat3_eq_prod3]
    rw [abs_mul, abs_mul]
    have hH0 := hH_i 0
    have hH1 := hH_i 1
    have hH2 := hH_i 2
    have hpow : (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) =
        t ^ (-(3 / 2 : ℝ)) := by
      have := inv_sqrt_cube_eq_rpow ht
      calc
        (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) =
            (1 / Real.sqrt t) ^ 3 := by ring
        _ = t ^ (-(3 / 2 : ℝ)) := this
    calc
      |heat1 t (x 0)| * |heat1 t (x 1)| * |heat1 t (x 2)| ≤
          (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) := by
        gcongr
      _ = t ^ (-(3 / 2 : ℝ)) := hpow
  unfold torusHeat0
  have hmean : |1 / (L : ℝ) ^ 3| = 1 / (L : ℝ) ^ 3 := by
    rw [abs_of_pos (by positivity)]
  calc
    |(torusHeat t L x - 1 / (L : ℝ) ^ 3) - heat3 t x| =
        |(torusHeat t L x - 1 / (L : ℝ) ^ 3) - heat3 t x| := rfl
    _ ≤ |torusHeat t L x - 1 / (L : ℝ) ^ 3| + |heat3 t x| := abs_sub _ _
    _ ≤ 124 / (L : ℝ) ^ 3 * Real.exp (-a) + t ^ (-(3 / 2 : ℝ)) :=
      add_le_add hprod_diff hheat3
    _ ≤ 300 / (L : ℝ) ^ 3 * Real.exp (-a) + t ^ (-(3 / 2 : ℝ)) := by
      have hpos : 0 ≤ 1 / (L : ℝ) ^ 3 * Real.exp (-a) := by positivity
      gcongr
      norm_num

lemma continuousOn_heat3 (x : Fin 3 → ℤ) :
    ContinuousOn (fun t : ℝ => heat3 t x) (Set.Ioi (0 : ℝ)) := by
  have hfun : (fun t : ℝ => heat3 t x) =
      fun t : ℝ => heat1 t (x 0) * heat1 t (x 1) * heat1 t (x 2) := by
    funext t
    exact heat3_eq_prod3 t x
  rw [hfun]
  exact ((continuousOn_heat1 (x 0)).mul (continuousOn_heat1 (x 1))).mul
    (continuousOn_heat1 (x 2))

lemma continuousOn_heat1Cycle (L : ℕ) (hL : 0 < L) (x : ℤ) :
    ContinuousOn (fun t : ℝ => heat1Cycle t L x) (Set.Ioi (0 : ℝ)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  let S : ℝ → ℂ := fun t =>
    ∑ j ∈ Finset.range L,
      Fz t 0 (gridTheta L j : ℂ) *
        Complex.exp (-(Complex.I * (x : ℂ) * (gridTheta L j : ℂ)))
  have hS_cont : Continuous S := by
    apply continuous_finset_sum
    intro j hj
    unfold Fz
    fun_prop
  have hreal_cont : Continuous (fun t : ℝ => (1 / (L : ℝ)) * (S t).re) :=
    continuous_const.mul (Complex.continuous_re.comp hS_cont)
  refine hreal_cont.continuousOn.congr ?_
  intro t ht
  have htpos : 0 < t := Set.mem_Ioi.mp ht
  have hgrid := heat1Cycle_eq_grid t htpos L hL x
  have hre : (S t).re = (L : ℝ) * heat1Cycle t L x := by
    have h := congrArg Complex.re hgrid
    have hleft : ((L : ℂ) * (heat1Cycle t L x : ℂ)).re =
        (L : ℝ) * heat1Cycle t L x := by
      have hcast : ((L : ℂ) * (heat1Cycle t L x : ℂ)) =
          (((L : ℝ) * heat1Cycle t L x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.ofReal_re]
    have hS : S t = (L : ℂ) * (heat1Cycle t L x : ℂ) := hgrid.symm
    rw [hS]
    exact hleft
  dsimp only
  rw [hre]
  field_simp [hLne]

lemma continuousOn_torusHeat (L : ℕ) (hL : 0 < L) (x : Fin 3 → ℤ) :
    ContinuousOn (fun t : ℝ => torusHeat t L x) (Set.Ioi (0 : ℝ)) := by
  have hfun : (fun t : ℝ => torusHeat t L x) =
      fun t : ℝ => heat1Cycle t L (x 0) * heat1Cycle t L (x 1) *
        heat1Cycle t L (x 2) := by
    funext t
    exact torusHeat_eq_prod3 t L x
  rw [hfun]
  exact ((continuousOn_heat1Cycle L hL (x 0)).mul
    (continuousOn_heat1Cycle L hL (x 1))).mul
    (continuousOn_heat1Cycle L hL (x 2))

lemma continuousOn_torusHeat0 (L : ℕ) (hL : 0 < L) (x : Fin 3 → ℤ) :
    ContinuousOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioi (0 : ℝ)) := by
  have hfun : (fun t : ℝ => torusHeat0 t L x) =
      fun t : ℝ => torusHeat t L x - 1 / (L : ℝ) ^ 3 := by
    funext t
    rfl
  rw [hfun]
  exact (continuousOn_torusHeat L hL x).sub continuousOn_const

lemma heat3_abs_le_rpow {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : Fin 3 → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4)
    (htlow : (L : ℝ) / 8 ≤ t) :
    |heat3 t x| ≤ t ^ (-(3 / 2 : ℝ)) := by
  rw [heat3_eq_prod3, abs_mul, abs_mul]
  have hH0 : |heat1 t (x 0)| ≤ 1 / Real.sqrt t :=
    heat1_abs_le_inv_sqrt_of_box ht hL (hx 0) htlow
  have hH1 : |heat1 t (x 1)| ≤ 1 / Real.sqrt t :=
    heat1_abs_le_inv_sqrt_of_box ht hL (hx 1) htlow
  have hH2 : |heat1 t (x 2)| ≤ 1 / Real.sqrt t :=
    heat1_abs_le_inv_sqrt_of_box ht hL (hx 2) htlow
  have hpow : (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) =
      t ^ (-(3 / 2 : ℝ)) := by
    have := inv_sqrt_cube_eq_rpow ht
    calc
      (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) =
          (1 / Real.sqrt t) ^ 3 := by ring
      _ = t ^ (-(3 / 2 : ℝ)) := this
  calc
    |heat1 t (x 0)| * |heat1 t (x 1)| * |heat1 t (x 2)| ≤
        (1 / Real.sqrt t) * (1 / Real.sqrt t) * (1 / Real.sqrt t) := by
      gcongr
    _ = t ^ (-(3 / 2 : ℝ)) := hpow

lemma torusHeat0_abs_le_small {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 4 ≤ L)
    {x : Fin 3 → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4)
    (htsmall : t ≤ (L : ℝ) / 8) :
    |torusHeat0 t L x| ≤ 400 := by
  have hD := torus_diff_bound_small ht hL hx htsmall
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha2 : 1 ≤ imageA2 L := by dsimp [imageA2]; nlinarith
  have hexp_le : Real.exp (-(imageA2 L)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hmean_le : 1 / (L : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hL1 : (1 : ℝ) ≤ L := by linarith
    exact one_le_pow₀ hL1 (n := 3)
  have hH : |heat3 t x| ≤ 1 := by
    rw [heat3_eq_prod3, abs_mul, abs_mul]
    have h0 := heat1_abs_le_one t ht.le (x 0)
    have h1 := heat1_abs_le_one t ht.le (x 1)
    have h2 := heat1_abs_le_one t ht.le (x 2)
    have h01 : |heat1 t (x 0)| * |heat1 t (x 1)| ≤ 1 := by
      calc
        |heat1 t (x 0)| * |heat1 t (x 1)| ≤ 1 * 1 :=
          mul_le_mul h0 h1 (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    calc
      |heat1 t (x 0)| * |heat1 t (x 1)| * |heat1 t (x 2)| ≤ 1 * 1 :=
        mul_le_mul h01 h2 (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have htri : |torusHeat0 t L x| ≤
      |torusHeat0 t L x - heat3 t x| + |heat3 t x| := by
    have := abs_add_le (torusHeat0 t L x - heat3 t x) (heat3 t x)
    have heq : (torusHeat0 t L x - heat3 t x) + heat3 t x = torusHeat0 t L x := by ring
    rwa [heq] at this
  have h300 : 300 * Real.exp (-(imageA2 L)) ≤ 300 := by nlinarith
  linarith

lemma integrableOn_Ioc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntegrableOn f (Set.Ioc a b) volume := by
  have h := hf.integrableOn_Icc (μ := volume)
  exact h.mono_set Set.Ioc_subset_Icc_self

lemma heat3_components_union {L : ℕ} (hL : 4 ≤ L) :
    Set.Ioi (0 : ℝ) =
      Set.Ioc 0 ((L : ℝ) / 8) ∪ (Set.Ioc ((L : ℝ) / 8) ((L : ℝ) ^ 2) ∪
        Set.Ioi ((L : ℝ) ^ 2)) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have ha_pos : (0 : ℝ) < (L : ℝ) / 8 := by positivity
  have hb_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hab : (L : ℝ) / 8 < (L : ℝ) ^ 2 := by
    nlinarith [hL4, hLpos]
  ext t
  simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  constructor
  · intro ht
    by_cases hta : t ≤ (L : ℝ) / 8
    · exact Or.inl ⟨ht, hta⟩
    · have hta' : (L : ℝ) / 8 < t := lt_of_not_ge hta
      by_cases htb : t ≤ (L : ℝ) ^ 2
      · exact Or.inr (Or.inl ⟨hta', htb⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge htb))
  · rintro (⟨ht, _⟩ | ⟨hta, _⟩ | htb)
    · exact ht
    · exact lt_trans ha_pos hta
    · exact lt_trans hb_pos htb

lemma integrableOn_heat3 {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    IntegrableOn (fun t : ℝ => heat3 t x) (Set.Ioi (0 : ℝ)) volume := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let a : ℝ := (L : ℝ) / 8
  let b : ℝ := (L : ℝ) ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by dsimp [a, b]; nlinarith [hL4, hLpos]
  have hcont := continuousOn_heat3 x
  have hunion := heat3_components_union hL
  -- region A
  have hA : IntegrableOn (fun t : ℝ => heat3 t x) (Set.Ioc 0 a) volume := by
    have hfin : volume (Set.Ioc (0:ℝ) a) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun t : ℝ => heat3 t x)
        (volume.restrict (Set.Ioc (0:ℝ) a)) := by
      have hsub : Set.Ioc (0:ℝ) a ⊆ Set.Ioi (0:ℝ) := by
        intro t ht; exact ht.1
      exact (hcont.mono hsub).aestronglyMeasurable
        (measurableSet_Ioc (a := (0:ℝ)) (b := a))
    have hbdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) a), ‖heat3 t x‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := a))] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := ht.1
      rw [heat3_eq_prod3, abs_mul, abs_mul]
      have h0 := heat1_abs_le_one t htpos.le (x 0)
      have h1 := heat1_abs_le_one t htpos.le (x 1)
      have h2 := heat1_abs_le_one t htpos.le (x 2)
      have h01 : |heat1 t (x 0)| * |heat1 t (x 1)| ≤ 1 := by
        calc
          |heat1 t (x 0)| * |heat1 t (x 1)| ≤ 1 * 1 :=
            mul_le_mul h0 h1 (abs_nonneg _) zero_le_one
          _ = 1 := by ring
      calc
        |heat1 t (x 0)| * |heat1 t (x 1)| * |heat1 t (x 2)| ≤ 1 * 1 :=
          mul_le_mul h01 h2 (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    exact IntegrableOn.of_bound hfin hmeas 1 hbdd
  -- region B
  have hB : IntegrableOn (fun t : ℝ => heat3 t x) (Set.Ioc a b) volume := by
    have hfin : volume (Set.Ioc a b) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun t : ℝ => heat3 t x)
        (volume.restrict (Set.Ioc a b)) := by
      have hsub : Set.Ioc a b ⊆ Set.Ioi (0:ℝ) := by
        intro t ht; exact lt_trans ha_pos ht.1
      exact (hcont.mono hsub).aestronglyMeasurable
        (measurableSet_Ioc (a := a) (b := b))
    have hbdd : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
        ‖heat3 t x‖ ≤ (1 / Real.sqrt a) ^ 3 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := a) (b := b))] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := lt_trans ha_pos ht.1
      have htlow : (L : ℝ) / 8 ≤ t := by
        dsimp [a] at ht
        exact le_of_lt ht.1
      have hbound := heat3_abs_le_rpow htpos hL hx htlow
      have hsqrt_ge : Real.sqrt a ≤ Real.sqrt t :=
        Real.sqrt_le_sqrt ht.1.le
      have hsqrt_pos_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hinv : 1 / Real.sqrt t ≤ 1 / Real.sqrt a :=
        one_div_le_one_div_of_le hsqrt_pos_a hsqrt_ge
      have hcube : (1 / Real.sqrt t) ^ 3 ≤ (1 / Real.sqrt a) ^ 3 := by
        have hnonneg : 0 ≤ 1 / Real.sqrt t := by positivity
        gcongr
      have hrpow : (1 / Real.sqrt t) ^ 3 = t ^ (-(3 / 2 : ℝ)) :=
        inv_sqrt_cube_eq_rpow htpos
      rw [← hrpow] at hbound
      exact le_trans hbound hcube
    exact IntegrableOn.of_bound hfin hmeas ((1 / Real.sqrt a) ^ 3) hbdd
  -- region C
  have hC : IntegrableOn (fun t : ℝ => heat3 t x) (Set.Ioi b) volume := by
    have hg : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi b) volume := by
      rw [integrableOn_Ioi_rpow_iff hb_pos]
      norm_num
    have hf_meas : AEStronglyMeasurable (fun t : ℝ => heat3 t x)
        (volume.restrict (Set.Ioi b)) := by
      have hsub : Set.Ioi b ⊆ Set.Ioi (0 : ℝ) := by
        intro t ht; exact lt_trans hb_pos ht
      exact ((hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi)
    have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi b),
        ‖heat3 t x‖ ≤ t ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := lt_trans hb_pos ht
      have htlow : (L : ℝ) / 8 ≤ t := by
        have htb : b < t := ht
        dsimp [b] at htb
        nlinarith [hL4, hLpos, htb]
      exact heat3_abs_le_rpow htpos hL hx htlow
    exact Integrable.mono' hg hf_meas hbound
  have hBC : IntegrableOn (fun t : ℝ => heat3 t x)
      (Set.Ioc a b ∪ Set.Ioi b) volume := hB.union hC
  have hABC : IntegrableOn (fun t : ℝ => heat3 t x)
      (Set.Ioc 0 a ∪ (Set.Ioc a b ∪ Set.Ioi b)) volume := hA.union hBC
  rw [hunion]
  exact hABC

lemma integrableOn_torusHeat0 {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    IntegrableOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioi (0 : ℝ)) volume := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let a : ℝ := (L : ℝ) / 8
  let b : ℝ := (L : ℝ) ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hcont := continuousOn_torusHeat0 L hLposN x
  have hunion := heat3_components_union hL
  -- region A
  have hA : IntegrableOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioc 0 a) volume := by
    have hfin : volume (Set.Ioc (0:ℝ) a) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun t : ℝ => torusHeat0 t L x)
        (volume.restrict (Set.Ioc (0:ℝ) a)) := by
      have hsub : Set.Ioc (0:ℝ) a ⊆ Set.Ioi (0:ℝ) := by
        intro t ht; exact ht.1
      exact (hcont.mono hsub).aestronglyMeasurable
        (measurableSet_Ioc (a := (0:ℝ)) (b := a))
    have hbdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) a),
        ‖torusHeat0 t L x‖ ≤ 400 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := a))] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := ht.1
      have htsmall : t ≤ (L : ℝ) / 8 := by
        dsimp [a] at ht
        exact ht.2
      exact torusHeat0_abs_le_small htpos hL hx htsmall
    exact IntegrableOn.of_bound hfin hmeas 400 hbdd
  -- region B
  let Cmid : ℝ := torusMidCoeff *
      (1 / ((L : ℝ) ^ 2 * Real.sqrt a) + 1 / ((L : ℝ) ^ 2 * a)) +
      1 / (L : ℝ) ^ 3 + (1 / Real.sqrt a) ^ 3
  have hCmid_nonneg : 0 ≤ Cmid := by
    dsimp [Cmid]
    have hmid : 0 ≤ torusMidCoeff := by
      dsimp [torusMidCoeff]
      positivity
    have h1 : 0 ≤ 1 / ((L : ℝ) ^ 2 * Real.sqrt a) := by positivity
    have h2 : 0 ≤ 1 / ((L : ℝ) ^ 2 * a) := by positivity
    have h3 : 0 ≤ 1 / (L : ℝ) ^ 3 := by positivity
    have h4 : 0 ≤ (1 / Real.sqrt a) ^ 3 := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg hmid (add_nonneg h1 h2)) h3) h4
  have hB : IntegrableOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioc a b) volume := by
    have hfin : volume (Set.Ioc a b) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun t : ℝ => torusHeat0 t L x)
        (volume.restrict (Set.Ioc a b)) := by
      have hsub : Set.Ioc a b ⊆ Set.Ioi (0:ℝ) := by
        intro t ht; exact lt_trans ha_pos ht.1
      exact (hcont.mono hsub).aestronglyMeasurable
        (measurableSet_Ioc (a := a) (b := b))
    have hbdd : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
        ‖torusHeat0 t L x‖ ≤ Cmid := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := a) (b := b))] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := lt_trans ha_pos ht.1
      have htlow : (L : ℝ) / 8 ≤ t := by
        dsimp [a] at ht
        exact le_of_lt ht.1
      have hthigh : t ≤ (L : ℝ) ^ 2 := by
        dsimp [b] at ht
        exact ht.2
      have hD := torus_diff_bound_mid htpos hL hx htlow hthigh
      have hH := heat3_abs_le_rpow htpos hL hx htlow
      have hsqrt_ge : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1.le
      have hsqrt_pos_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hinv_sqrt : 1 / Real.sqrt t ≤ 1 / Real.sqrt a :=
        one_div_le_one_div_of_le hsqrt_pos_a hsqrt_ge
      have hinv_t : 1 / t ≤ 1 / a :=
        one_div_le_one_div_of_le ha_pos ht.1.le
      have hterm1 : 1 / ((L : ℝ) ^ 2 * Real.sqrt t) ≤
          1 / ((L : ℝ) ^ 2 * Real.sqrt a) := by
        gcongr
      have hterm2 : 1 / ((L : ℝ) ^ 2 * t) ≤
          1 / ((L : ℝ) ^ 2 * a) := by
        gcongr
      have hD_le : |torusHeat0 t L x - heat3 t x| ≤
          torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt a) +
            1 / ((L : ℝ) ^ 2 * a)) + 1 / (L : ℝ) ^ 3 := by
        have hsum := hD
        have hmul := mul_le_mul_of_nonneg_left
          (add_le_add hterm1 hterm2) (show 0 ≤ torusMidCoeff by
            dsimp [torusMidCoeff]; positivity)
        have heq : torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt a) +
            1 / ((L : ℝ) ^ 2 * a)) =
            torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt a)) +
              torusMidCoeff * (1 / ((L : ℝ) ^ 2 * a)) := by ring
        calc
          |torusHeat0 t L x - heat3 t x| ≤
              torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
                1 / ((L : ℝ) ^ 2 * t)) + 1 / (L : ℝ) ^ 3 := hD
          _ ≤ torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt a) +
                1 / ((L : ℝ) ^ 2 * a)) + 1 / (L : ℝ) ^ 3 := by
            have h1 : torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt t) +
                1 / ((L : ℝ) ^ 2 * t)) ≤
                torusMidCoeff * (1 / ((L : ℝ) ^ 2 * Real.sqrt a) +
                  1 / ((L : ℝ) ^ 2 * a)) := by
              have := mul_le_mul_of_nonneg_left
                (add_le_add hterm1 hterm2)
                (show 0 ≤ torusMidCoeff by dsimp [torusMidCoeff]; positivity)
              linarith
            linarith
      have hH_le : |heat3 t x| ≤ (1 / Real.sqrt a) ^ 3 := by
        have hrpow : (1 / Real.sqrt t) ^ 3 = t ^ (-(3 / 2 : ℝ)) :=
          inv_sqrt_cube_eq_rpow htpos
        rw [← hrpow] at hH
        have hcube : (1 / Real.sqrt t) ^ 3 ≤ (1 / Real.sqrt a) ^ 3 := by
          have hnonneg : 0 ≤ 1 / Real.sqrt t := by positivity
          gcongr
        exact le_trans hH hcube
      have htri : |torusHeat0 t L x| ≤
          |torusHeat0 t L x - heat3 t x| + |heat3 t x| := by
        have := abs_add_le (torusHeat0 t L x - heat3 t x) (heat3 t x)
        have heq : (torusHeat0 t L x - heat3 t x) + heat3 t x = torusHeat0 t L x := by
          ring
        rwa [heq] at this
      dsimp [Cmid]
      linarith [htri, hD_le, hH_le]
    exact IntegrableOn.of_bound hfin hmeas Cmid hbdd
  -- region C
  have hC : IntegrableOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioi b) volume := by
    let c1 : ℝ := 300 / (L : ℝ) ^ 3
    let c2 : ℝ := -16 / (L : ℝ) ^ 2
    have hc2 : c2 < 0 := by
      dsimp [c2]
      have hL2 : 0 < (L : ℝ) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by norm_num) hL2
    have hg_exp : IntegrableOn (fun t : ℝ => Real.exp (c2 * t))
        (Set.Ioi b) volume := integrableOn_exp_mul_Ioi hc2 b
    have hg1 : IntegrableOn (fun t : ℝ => c1 * Real.exp (c2 * t))
        (Set.Ioi b) volume := hg_exp.const_mul c1
    have hg_rpow : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
        (Set.Ioi b) volume := by
      rw [integrableOn_Ioi_rpow_iff hb_pos]
      norm_num
    have hg2 : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        (Set.Ioi b) volume := hg_rpow.const_mul 2
    have hg : IntegrableOn (fun t : ℝ =>
        c1 * Real.exp (c2 * t) + 2 * t ^ (-(3 / 2 : ℝ)))
        (Set.Ioi b) volume := hg1.add hg2
    have hf_meas : AEStronglyMeasurable (fun t : ℝ => torusHeat0 t L x)
        (volume.restrict (Set.Ioi b)) := by
      have hsub : Set.Ioi b ⊆ Set.Ioi (0 : ℝ) := by
        intro t ht; exact lt_trans hb_pos ht
      exact ((hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi)
    have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi b),
        ‖torusHeat0 t L x‖ ≤
          c1 * Real.exp (c2 * t) + 2 * t ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      have htpos : 0 < t := lt_trans hb_pos ht
      have htb : b < t := ht
      have htlow : (L : ℝ) ^ 2 ≤ t := by
        dsimp [b] at htb
        exact le_of_lt htb
      have hL8 : (L : ℝ) / 8 ≤ t := by
        nlinarith [hL4, hLpos, htlow]
      have hD := torus_diff_bound_large htpos hL hx htlow
      have hH := heat3_abs_le_rpow htpos hL hx hL8
      have hexp_eq : Real.exp (-(16 * t / (L : ℝ) ^ 2)) =
          Real.exp (c2 * t) := by
        congr 1
        dsimp [c2]
        ring
      rw [hexp_eq] at hD
      have htri : |torusHeat0 t L x| ≤
          |torusHeat0 t L x - heat3 t x| + |heat3 t x| := by
        have := abs_add_le (torusHeat0 t L x - heat3 t x) (heat3 t x)
        have heq : (torusHeat0 t L x - heat3 t x) + heat3 t x = torusHeat0 t L x := by
          ring
        rwa [heq] at this
      have hc1_eq : 300 / (L : ℝ) ^ 3 * Real.exp (c2 * t) =
          c1 * Real.exp (c2 * t) := rfl
      calc
        |torusHeat0 t L x| ≤
            |torusHeat0 t L x - heat3 t x| + |heat3 t x| := htri
        _ ≤ (300 / (L : ℝ) ^ 3 * Real.exp (c2 * t) +
              t ^ (-(3 / 2 : ℝ))) + t ^ (-(3 / 2 : ℝ)) :=
          add_le_add hD hH
        _ = c1 * Real.exp (c2 * t) + 2 * t ^ (-(3 / 2 : ℝ)) := by
          dsimp [c1]
          ring
    exact Integrable.mono' hg hf_meas hbound
  have hBC : IntegrableOn (fun t : ℝ => torusHeat0 t L x)
      (Set.Ioc a b ∪ Set.Ioi b) volume := hB.union hC
  have hABC : IntegrableOn (fun t : ℝ => torusHeat0 t L x)
      (Set.Ioc 0 a ∪ (Set.Ioc a b ∪ Set.Ioi b)) volume := hA.union hBC
  rw [hunion]
  exact hABC

lemma volume_real_Ioc_eq {u v : ℝ} (huv : u ≤ v) :
    volume.real (Set.Ioc u v) = v - u := by
  rw [MeasureTheory.Measure.real, Real.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr huv)

lemma abs_setIntegral_le_integral_bound {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (h : ∀ x ∈ s, |f x| ≤ g x) :
    |∫ x in s, f x| ≤ ∫ x in s, g x := by
  have hfabs : IntegrableOn (fun x => |f x|) s volume :=
    MeasureTheory.Integrable.abs hf
  calc
    |∫ x in s, f x| ≤ ∫ x in s, |f x| :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x in s, g x := setIntegral_mono_on hfabs hg hs h

lemma integral_Ioc_inv_sqrt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, 1 / Real.sqrt t) =
      2 * (Real.sqrt b - Real.sqrt a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [← intervalIntegral.integral_of_le hab]
  have hcongr : Set.EqOn (fun t : ℝ => 1 / Real.sqrt t)
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.uIcc a b) := by
    intro t ht
    have hmem : t ∈ Set.Icc a b := by
      rw [Set.uIcc_of_le hab] at ht
      exact ht
    have htpos : 0 < t := lt_of_lt_of_le ha hmem.1
    dsimp only
    rw [Real.sqrt_eq_rpow, one_div]
    exact (Real.rpow_neg htpos.le (1 / 2 : ℝ)).symm
  have h := intervalIntegral.integral_congr (μ := volume) hcongr
  rw [h]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hbpow : b ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt b := by
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  have hapow : a ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt a := by
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  rw [hbpow, hapow]
  ring

lemma integral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, (1 / t)) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [← intervalIntegral.integral_of_le hab]
  have hfun : (fun t : ℝ => 1 / t) = fun t : ℝ => t⁻¹ := by
    funext t; rw [one_div]
  rw [hfun]
  exact integral_inv_of_pos ha hb

lemma exp_neg_imageA2_le {L : ℕ} (hL : 4 ≤ L) :
    Real.exp (-(imageA2 L)) ≤ 2048 / (81 * (L : ℝ) ^ 2) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have h := four_exp_imageA2_le hL
  have harg : -(9 / 32 : ℝ) * (L : ℝ) = -(imageA2 L) := by
    dsimp [imageA2]
    ring
  rw [harg] at h
  have hdiv := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)
  have h4e : (4 * Real.exp (-(imageA2 L))) / 4 = Real.exp (-(imageA2 L)) := by ring
  rw [h4e] at hdiv
  calc
    Real.exp (-(imageA2 L)) ≤
        (8192 / (81 * (L : ℝ) ^ 2)) / 4 := hdiv
    _ = 2048 / (81 * (L : ℝ) ^ 2) := by
      field_simp [hLpos.ne']
      ring

lemma integral_diff_small_le {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    |∫ t in Set.Ioc 0 ((L : ℝ) / 8),
      (torusHeat0 t L x - heat3 t x)| ≤ 1000 / (L : ℝ) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let a : ℝ := (L : ℝ) / 8
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hDint : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_torusHeat0 hL hx).sub (integrableOn_heat3 hL hx)
  have hDIoc : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioc 0 a) volume := by
    apply hDint.mono_set
    intro t ht
    exact ht.1
  let MA : ℝ := 300 * Real.exp (-(imageA2 L)) + 1 / (L : ℝ) ^ 3
  have hg : IntegrableOn (fun _ : ℝ => MA) (Set.Ioc 0 a) volume := by
    have hcont : ContinuousOn (fun _ : ℝ => MA) (Set.Icc 0 a) :=
      continuousOn_const
    exact integrableOn_Ioc_of_continuousOn hcont
  have hbound : ∀ t ∈ Set.Ioc 0 a,
      |torusHeat0 t L x - heat3 t x| ≤ MA := by
    intro t ht
    have htpos : 0 < t := ht.1
    have htsmall : t ≤ (L : ℝ) / 8 := by
      dsimp [a] at ht
      exact ht.2
    exact torus_diff_bound_small htpos hL hx htsmall
  have habs := abs_setIntegral_le_integral_bound measurableSet_Ioc hDIoc hg hbound
  have hint_const : (∫ _ : ℝ in Set.Ioc 0 a, MA) = a * MA := by
    rw [MeasureTheory.setIntegral_const]
    rw [volume_real_Ioc_eq (le_of_lt ha_pos)]
    simp [smul_eq_mul]
  rw [hint_const] at habs
  refine le_trans habs ?_
  have hexp := exp_neg_imageA2_le hL
  have haeq : a = (L : ℝ) / 8 := rfl
  have hcalc1 : a * (300 * Real.exp (-(imageA2 L))) ≤
      (L : ℝ) / 8 * (300 * (2048 / (81 * (L : ℝ) ^ 2))) := by
    dsimp [a]
    gcongr
  have hcalc2 : a * (1 / (L : ℝ) ^ 3) = 1 / (8 * (L : ℝ) ^ 2) := by
    dsimp [a]
    field_simp [hLpos.ne']
  have hcalc1' : (L : ℝ) / 8 * (300 * (2048 / (81 * (L : ℝ) ^ 2))) =
      25600 / (27 * (L : ℝ)) := by
    field_simp [hLpos.ne']
    ring
  have hcalc2' : 1 / (8 * (L : ℝ) ^ 2) ≤ 1 / (8 * (L : ℝ)) := by
    have hLge1 : (1 : ℝ) ≤ L := by linarith
    have hden_le : 8 * (L : ℝ) ≤ 8 * (L : ℝ) ^ 2 := by nlinarith [hLge1, hLpos]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hsum : a * MA ≤
      25600 / (27 * (L : ℝ)) + 1 / (8 * (L : ℝ)) := by
    dsimp [MA]
    rw [mul_add, hcalc2]
    have h1 := hcalc1
    rw [hcalc1'] at h1
    linarith
  have hconst : 25600 / (27 * (L : ℝ)) + 1 / (8 * (L : ℝ)) ≤
      1000 / (L : ℝ) := by
    have heq : 25600 / (27 * (L : ℝ)) + 1 / (8 * (L : ℝ)) =
        (25600 / 27 + 1 / 8) / (L : ℝ) := by
      field_simp [hLpos.ne']
    rw [heq]
    have hnum : (25600 / 27 + 1 / 8 : ℝ) ≤ 1000 := by norm_num
    exact div_le_div_of_nonneg_right hnum hLpos.le
  exact le_trans hsum hconst

lemma integrableOn_Ioc_inv_sqrt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt t) (Set.Ioc a b) volume := by
  apply integrableOn_Ioc_of_continuousOn
  apply ContinuousOn.div continuousOn_const continuous_sqrt.continuousOn
  intro t ht
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le ha ht.1)).ne'

lemma integrableOn_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => 1 / t) (Set.Ioc a b) volume := by
  apply integrableOn_Ioc_of_continuousOn
  apply ContinuousOn.div continuousOn_const continuous_id.continuousOn
  intro t ht
  exact (lt_of_lt_of_le ha ht.1).ne'

lemma integral_diff_mid_le {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    |∫ t in Set.Ioc ((L : ℝ) / 8) ((L : ℝ) ^ 2),
      (torusHeat0 t L x - heat3 t x)| ≤
      (10 * torusMidCoeff + 1) / (L : ℝ) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let a : ℝ := (L : ℝ) / 8
  let b : ℝ := (L : ℝ) ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    have hLge1 : (1 : ℝ) ≤ L := by linarith
    have : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith [hLge1, hLpos]
    linarith
  have hDint : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_torusHeat0 hL hx).sub (integrableOn_heat3 hL hx)
  have hDIoc : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioc a b) volume := by
    apply hDint.mono_set
    intro t ht
    exact lt_trans ha_pos ht.1
  let f1 : ℝ → ℝ := fun t => (1 / (L : ℝ) ^ 2) * (1 / Real.sqrt t)
  let f2 : ℝ → ℝ := fun t => (1 / (L : ℝ) ^ 2) * (1 / t)
  let MB : ℝ → ℝ := fun t =>
    torusMidCoeff * (f1 t + f2 t) + 1 / (L : ℝ) ^ 3
  have hsq1 : IntegrableOn (fun t : ℝ => 1 / Real.sqrt t) (Set.Ioc a b) volume :=
    integrableOn_Ioc_inv_sqrt ha_pos hab
  have hsq2 : IntegrableOn (fun t : ℝ => 1 / t) (Set.Ioc a b) volume :=
    integrableOn_Ioc_inv ha_pos hab
  have hf1 : IntegrableOn f1 (Set.Ioc a b) volume :=
    MeasureTheory.Integrable.const_mul hsq1 (1 / (L : ℝ) ^ 2)
  have hf2 : IntegrableOn f2 (Set.Ioc a b) volume :=
    MeasureTheory.Integrable.const_mul hsq2 (1 / (L : ℝ) ^ 2)
  have hf12 : IntegrableOn (fun t => f1 t + f2 t) (Set.Ioc a b) volume :=
    hf1.add hf2
  have hg1 : IntegrableOn (fun t => torusMidCoeff * (f1 t + f2 t))
      (Set.Ioc a b) volume :=
    MeasureTheory.Integrable.const_mul hf12 torusMidCoeff
  have hgc : IntegrableOn (fun _ : ℝ => 1 / (L : ℝ) ^ 3) (Set.Ioc a b) volume :=
    integrableOn_Ioc_of_continuousOn continuousOn_const
  have hMB : IntegrableOn MB (Set.Ioc a b) volume := by
    have := hg1.add hgc
    convert this using 1
  have hbound : ∀ t ∈ Set.Ioc a b,
      |torusHeat0 t L x - heat3 t x| ≤ MB t := by
    intro t ht
    have htpos : 0 < t := lt_trans ha_pos ht.1
    have htlow : (L : ℝ) / 8 ≤ t := by
      dsimp [a] at ht
      exact le_of_lt ht.1
    have hthigh : t ≤ (L : ℝ) ^ 2 := by
      dsimp [b] at ht
      exact ht.2
    have hD := torus_diff_bound_mid htpos hL hx htlow hthigh
    have hrew1 : 1 / ((L : ℝ) ^ 2 * Real.sqrt t) = f1 t := by
      dsimp [f1]
      have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
      have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      field_simp [hLne, hsqrt_ne]
    have hrew2 : 1 / ((L : ℝ) ^ 2 * t) = f2 t := by
      dsimp [f2]
      have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
      have htne : t ≠ 0 := htpos.ne'
      field_simp [hLne, htne]
    rw [hrew1, hrew2] at hD
    exact hD
  have habs := abs_setIntegral_le_integral_bound measurableSet_Ioc hDIoc hMB hbound
  have hint1 : (∫ t in Set.Ioc a b, f1 t) =
      (1 / (L : ℝ) ^ 2) * (2 * (Real.sqrt b - Real.sqrt a)) := by
    dsimp [f1]
    rw [MeasureTheory.integral_const_mul]
    rw [integral_Ioc_inv_sqrt ha_pos hab]
  have hint2 : (∫ t in Set.Ioc a b, f2 t) =
      (1 / (L : ℝ) ^ 2) * Real.log (b / a) := by
    dsimp [f2]
    rw [MeasureTheory.integral_const_mul]
    rw [integral_Ioc_inv ha_pos hab]
  have hintMB : (∫ t in Set.Ioc a b, MB t) =
      torusMidCoeff * ((1 / (L : ℝ) ^ 2) * (2 * (Real.sqrt b - Real.sqrt a)) +
        (1 / (L : ℝ) ^ 2) * Real.log (b / a)) +
        1 / (L : ℝ) ^ 3 * (b - a) := by
    dsimp [MB]
    have h1 : (∫ t in Set.Ioc a b, torusMidCoeff * (f1 t + f2 t) +
        1 / (L : ℝ) ^ 3) =
        (∫ t in Set.Ioc a b, torusMidCoeff * (f1 t + f2 t)) +
          (∫ t in Set.Ioc a b, (1 / (L : ℝ) ^ 3)) := by
      rw [MeasureTheory.integral_add hg1 hgc]
    rw [h1]
    have h2 : (∫ t in Set.Ioc a b, torusMidCoeff * (f1 t + f2 t)) =
        torusMidCoeff * (∫ t in Set.Ioc a b, (f1 t + f2 t)) := by
      rw [MeasureTheory.integral_const_mul]
    rw [h2]
    have h3 : (∫ t in Set.Ioc a b, (f1 t + f2 t)) =
        (∫ t in Set.Ioc a b, f1 t) + (∫ t in Set.Ioc a b, f2 t) := by
      rw [MeasureTheory.integral_add hf1 hf2]
    rw [h3, hint1, hint2]
    have hconst_int : (∫ _ : ℝ in Set.Ioc a b, (1 / (L : ℝ) ^ 3)) =
        1 / (L : ℝ) ^ 3 * (b - a) := by
      rw [MeasureTheory.setIntegral_const]
      rw [volume_real_Ioc_eq hab]
      simp [smul_eq_mul]
      ring
    rw [hconst_int]
  rw [hintMB] at habs
  refine le_trans habs ?_
  have hb_eq : b = (L : ℝ) ^ 2 := rfl
  have ha_eq : a = (L : ℝ) / 8 := rfl
  have hsqrt_b : Real.sqrt b = L := by
    dsimp [b]
    exact Real.sqrt_sq hLpos.le
  have hsqrt_diff_le : Real.sqrt b - Real.sqrt a ≤ L := by
    rw [hsqrt_b]
    have hna : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    linarith
  have hlog_le : Real.log (b / a) ≤ 8 * L := by
    have hratio : b / a = 8 * (L : ℝ) := by
      dsimp [a, b]
      field_simp [hLpos.ne']
    rw [hratio]
    exact Real.log_le_self (by positivity)
  have hb_minus_a_le : b - a ≤ b := by
    have hna : 0 ≤ a := le_of_lt ha_pos
    linarith
  have hterm1 : (1 / (L : ℝ) ^ 2) * (2 * (Real.sqrt b - Real.sqrt a)) ≤
      2 / (L : ℝ) := by
    have h2 : 2 * (Real.sqrt b - Real.sqrt a) ≤ 2 * L := by linarith
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)
    have hrew : (1 / (L : ℝ) ^ 2) * (2 * L) = 2 / (L : ℝ) := by
      field_simp [hLpos.ne']
    linarith
  have hterm2 : (1 / (L : ℝ) ^ 2) * Real.log (b / a) ≤ 8 / (L : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)
    have hrew : (1 / (L : ℝ) ^ 2) * (8 * L) = 8 / (L : ℝ) := by
      field_simp [hLpos.ne']
    linarith
  have hterm3 : 1 / (L : ℝ) ^ 3 * (b - a) ≤ 1 / (L : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb_minus_a_le
      (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 3)
    have hrew : 1 / (L : ℝ) ^ 3 * b = 1 / (L : ℝ) := by
      dsimp [b]
      field_simp [hLpos.ne']
    linarith
  have hinner : (1 / (L : ℝ) ^ 2) * (2 * (Real.sqrt b - Real.sqrt a)) +
      (1 / (L : ℝ) ^ 2) * Real.log (b / a) ≤ 10 / (L : ℝ) := by
    have hsum' : 2 / (L : ℝ) + 8 / (L : ℝ) = 10 / (L : ℝ) := by ring
    linarith [hterm1, hterm2, hsum']
  have hmulcoef := mul_le_mul_of_nonneg_left hinner
    (by dsimp [torusMidCoeff]; positivity : (0 : ℝ) ≤ torusMidCoeff)
  have htotal : torusMidCoeff * ((1 / (L : ℝ) ^ 2) *
      (2 * (Real.sqrt b - Real.sqrt a)) +
      (1 / (L : ℝ) ^ 2) * Real.log (b / a)) +
      1 / (L : ℝ) ^ 3 * (b - a) ≤
      (10 * torusMidCoeff + 1) / (L : ℝ) := by
    have heq : (10 * torusMidCoeff + 1) / (L : ℝ) =
        10 * torusMidCoeff / (L : ℝ) + 1 / (L : ℝ) := by ring
    rw [heq]
    have hcoef_eq : torusMidCoeff * (10 / (L : ℝ)) = 10 * torusMidCoeff / (L : ℝ) := by ring
    nlinarith [hmulcoef, hterm3]
  exact htotal

lemma integral_diff_large_le {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    |∫ t in Set.Ioi ((L : ℝ) ^ 2), (torusHeat0 t L x - heat3 t x)| ≤
      21 / (L : ℝ) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let b : ℝ := (L : ℝ) ^ 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let c1 : ℝ := 300 / (L : ℝ) ^ 3
  let c2 : ℝ := -16 / (L : ℝ) ^ 2
  have hc2 : c2 < 0 := by
    dsimp [c2]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hDint : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_torusHeat0 hL hx).sub (integrableOn_heat3 hL hx)
  have hDIoc : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioi b) volume := by
    apply hDint.mono_set
    intro t ht
    exact lt_trans hb_pos ht
  have hg_exp : IntegrableOn (fun t : ℝ => Real.exp (c2 * t))
      (Set.Ioi b) volume := integrableOn_exp_mul_Ioi hc2 b
  have hg1 : IntegrableOn (fun t : ℝ => c1 * Real.exp (c2 * t))
      (Set.Ioi b) volume := hg_exp.const_mul c1
  have hg_rpow : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
      (Set.Ioi b) volume := by
    rw [integrableOn_Ioi_rpow_iff hb_pos]
    norm_num
  have hg : IntegrableOn (fun t : ℝ =>
      c1 * Real.exp (c2 * t) + t ^ (-(3 / 2 : ℝ))) (Set.Ioi b) volume :=
    hg1.add hg_rpow
  have hbound : ∀ t ∈ Set.Ioi b,
      |torusHeat0 t L x - heat3 t x| ≤
        c1 * Real.exp (c2 * t) + t ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have htb : b < t := ht
    have htpos : 0 < t := lt_trans hb_pos ht
    have htlow : (L : ℝ) ^ 2 ≤ t := by
      dsimp [b] at htb
      exact le_of_lt htb
    have hD := torus_diff_bound_large htpos hL hx htlow
    have hexp_eq : Real.exp (-(16 * t / (L : ℝ) ^ 2)) =
        Real.exp (c2 * t) := by
      congr 1
      dsimp [c2]
      ring
    have hc1_eq : 300 / (L : ℝ) ^ 3 * Real.exp (-(16 * t / (L : ℝ) ^ 2)) =
        c1 * Real.exp (c2 * t) := by
      rw [hexp_eq]
    rw [hc1_eq] at hD
    exact hD
  have habs := abs_setIntegral_le_integral_bound measurableSet_Ioi hDIoc hg hbound
  have hint_g : (∫ t in Set.Ioi b,
      (c1 * Real.exp (c2 * t) + t ^ (-(3 / 2 : ℝ)))) =
      (∫ t in Set.Ioi b, c1 * Real.exp (c2 * t)) +
        (∫ t in Set.Ioi b, t ^ (-(3 / 2 : ℝ))) := by
    rw [MeasureTheory.integral_add hg1 hg_rpow]
  have hint_exp : (∫ t in Set.Ioi b, c1 * Real.exp (c2 * t)) =
      c1 * ((L : ℝ) ^ 2 / 16 * Real.exp (-16)) := by
    have h1 : (∫ t in Set.Ioi b, c1 * Real.exp (c2 * t)) =
        c1 * (∫ t in Set.Ioi b, Real.exp (c2 * t)) := by
      rw [MeasureTheory.integral_const_mul]
    rw [h1, integral_exp_mul_Ioi hc2 b]
    have hc2b : c2 * b = -16 := by
      dsimp [c2, b]
      field_simp [hLpos.ne']
    have hexp_arg : Real.exp (c2 * b) = Real.exp (-16) := by rw [hc2b]
    rw [hexp_arg]
    have heq : -Real.exp (-16) / c2 = (L : ℝ) ^ 2 / 16 * Real.exp (-16) := by
      dsimp [c2]
      field_simp [hLpos.ne']
    rw [heq]
  have hint_rpow : (∫ t in Set.Ioi b, t ^ (-(3 / 2 : ℝ))) =
      2 / (L : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) hb_pos]
    have hbpow : b ^ (-(3 / 2 : ℝ) + 1) = (L : ℝ)⁻¹ := by
      dsimp [b]
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      rw [← Real.rpow_natCast (x := (L : ℝ)) (n := 2)]
      rw [← Real.rpow_mul hLpos.le]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hbpow]
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
    field_simp [hLpos.ne']
  rw [hint_g, hint_exp, hint_rpow] at habs
  refine le_trans habs ?_
  have hexp_le_one : Real.exp (-16) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hterm_exp : c1 * ((L : ℝ) ^ 2 / 16 * Real.exp (-16)) ≤ 19 / (L : ℝ) := by
    dsimp [c1]
    have heq : 300 / (L : ℝ) ^ 3 * ((L : ℝ) ^ 2 / 16 * Real.exp (-16)) =
        300 / 16 * Real.exp (-16) / (L : ℝ) := by
      field_simp [hLpos.ne']
    rw [heq]
    have hexp_bound : 300 / 16 * Real.exp (-16) ≤ 19 := by
      have : 300 / 16 * Real.exp (-16) ≤ 300 / 16 := by
        have hcoef : 0 ≤ (300 / 16 : ℝ) := by positivity
        nlinarith [hexp_le_one, hcoef]
      norm_num at this ⊢
      linarith
    exact div_le_div_of_nonneg_right hexp_bound hLpos.le
  have hterm_rpow : 2 / (L : ℝ) + 19 / (L : ℝ) = 21 / (L : ℝ) := by ring
  linarith

theorem torusGreen_sub_cubicGreen_bound {L : ℕ} (hL : 4 ≤ L) {x : Fin 3 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ (L : ℝ) / 4) :
    |torusGreen L x - cubicGreen x| ≤
      (1022 + 10 * torusMidCoeff) / (L : ℝ) := by
  have hLposN : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLposN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let a : ℝ := (L : ℝ) / 8
  let b : ℝ := (L : ℝ) ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hT0int : IntegrableOn (fun t : ℝ => torusHeat0 t L x) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_torusHeat0 hL hx
  have hH3int : IntegrableOn (fun t : ℝ => heat3 t x) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_heat3 hL hx
  have hDint : IntegrableOn (fun t : ℝ => torusHeat0 t L x - heat3 t x)
      (Set.Ioi (0 : ℝ)) volume := hT0int.sub hH3int
  have hsub : torusGreen L x - cubicGreen x =
      ∫ t in Set.Ioi (0 : ℝ), (torusHeat0 t L x - heat3 t x) := by
    unfold torusGreen cubicGreen
    exact (MeasureTheory.integral_sub hT0int hH3int).symm
  -- split the integral over the three time ranges
  have hunion := heat3_components_union hL
  let D : ℝ → ℝ := fun t => torusHeat0 t L x - heat3 t x
  have hD_A : IntegrableOn D (Set.Ioc 0 a) volume := by
    apply hDint.mono_set
    intro t ht
    exact ht.1
  have hD_B : IntegrableOn D (Set.Ioc a b) volume := by
    apply hDint.mono_set
    intro t ht
    exact lt_trans ha_pos ht.1
  have hD_C : IntegrableOn D (Set.Ioi b) volume := by
    apply hDint.mono_set
    intro t ht
    exact lt_trans hb_pos ht
  have hD_BC : IntegrableOn D (Set.Ioc a b ∪ Set.Ioi b) volume :=
    hD_B.union hD_C
  have hab : a < b := by
    dsimp [a, b]
    have hLge1 : (1 : ℝ) ≤ L := by linarith
    have hsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith [hLge1, hLpos]
    linarith
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b ∪ Set.Ioi b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases ht2 with ht2 | ht2
    · have := ht1.2
      have := ht2.1
      linarith
    · have := ht1.2
      rw [Set.mem_Ioi] at ht2
      linarith
  have hdisj2 : Disjoint (Set.Ioc a b) (Set.Ioi b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have := ht1.2
    rw [Set.mem_Ioi] at ht2
    linarith
  have hsplit1 := MeasureTheory.setIntegral_union (f := D) hdisj1
    (measurableSet_Ioc.union measurableSet_Ioi) hD_A hD_BC
  have hsplit2 := MeasureTheory.setIntegral_union (f := D) hdisj2
    measurableSet_Ioi hD_B hD_C
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), D t) =
      (∫ t in Set.Ioc 0 a, D t) +
        ((∫ t in Set.Ioc a b, D t) + (∫ t in Set.Ioi b, D t)) := by
    rw [hunion, hsplit1, hsplit2]
  have hI1 := integral_diff_small_le hL hx
  have hI2 := integral_diff_mid_le hL hx
  have hI3 := integral_diff_large_le hL hx
  have hI1' : |∫ t in Set.Ioc 0 a, D t| ≤ 1000 / (L : ℝ) := by
    simpa [D, a] using hI1
  have hI2' : |∫ t in Set.Ioc a b, D t| ≤
      (10 * torusMidCoeff + 1) / (L : ℝ) := by
    simpa [D, a, b] using hI2
  have hI3' : |∫ t in Set.Ioi b, D t| ≤ 21 / (L : ℝ) := by
    simpa [D, b] using hI3
  have htri1 := abs_add_le (∫ t in Set.Ioc 0 a, D t)
    ((∫ t in Set.Ioc a b, D t) + (∫ t in Set.Ioi b, D t))
  have htri2 := abs_add_le (∫ t in Set.Ioc a b, D t) (∫ t in Set.Ioi b, D t)
  have hsum_bound : |∫ t in Set.Ioi (0 : ℝ), D t| ≤
      1000 / (L : ℝ) + ((10 * torusMidCoeff + 1) / (L : ℝ) + 21 / (L : ℝ)) := by
    rw [hsplit]
    have h1 : |(∫ t in Set.Ioc 0 a, D t) +
        ((∫ t in Set.Ioc a b, D t) + (∫ t in Set.Ioi b, D t))| ≤
        |∫ t in Set.Ioc 0 a, D t| +
          |(∫ t in Set.Ioc a b, D t) + (∫ t in Set.Ioi b, D t)| := htri1
    have h2 : |(∫ t in Set.Ioc a b, D t) + (∫ t in Set.Ioi b, D t)| ≤
        |∫ t in Set.Ioc a b, D t| + |∫ t in Set.Ioi b, D t| := htri2
    linarith [h1, h2, hI1', hI2', hI3']
  have hconst_eq : 1000 / (L : ℝ) +
      ((10 * torusMidCoeff + 1) / (L : ℝ) + 21 / (L : ℝ)) =
      (1022 + 10 * torusMidCoeff) / (L : ℝ) := by
    field_simp [hLpos.ne']
    ring
  rw [hsub]
  exact le_trans hsum_bound (le_of_eq hconst_eq)

theorem torus_green_axis_tail :
    Tendsto (fun n : ℕ => (n : ℝ) * torusGreen (n ^ 2) (axisPoint n))
      atTop (𝓝 (1 / (4 * Real.pi))) := by
  let C : ℝ := 1022 + 10 * torusMidCoeff
  refine bulk_tail (fun n : ℕ => (n : ℝ)) (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))
    (fun n : ℕ => torusGreen (n ^ 2) (axisPoint n))
    (fun n : ℕ => axisGreen n) C ?hbulk ?himage ?hinf
  · have htend : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    field_simp [hnR.ne']
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hL : 4 ≤ n ^ 2 := by nlinarith
    have hnpos : 0 < (n : ℝ) := by positivity
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : ∀ i : Fin 3, |(axisPoint n i : ℝ)| ≤ (((n ^ 2 : ℕ) : ℝ)) / 4 := by
      intro i
      unfold axisPoint
      by_cases hi : i = 0
      · simp [hi]
        nlinarith [hnpos, hnR]
      · simp [hi]
        positivity
    have hb := torusGreen_sub_cubicGreen_bound hL hx
    have hcubic : cubicGreen (axisPoint n) = axisGreen n := rfl
    have hLcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
    have hbound : |(n : ℝ) * (torusGreen (n ^ 2) (axisPoint n) - axisGreen n)| ≤
        C * ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by
      have hb' := hb
      rw [hcubic] at hb'
      have habs : |(n : ℝ) * (torusGreen (n ^ 2) (axisPoint n) - axisGreen n)| =
          (n : ℝ) * |torusGreen (n ^ 2) (axisPoint n) - axisGreen n| := by
        rw [abs_mul, abs_of_nonneg (le_of_lt hnpos)]
      rw [habs]
      have hbC : |torusGreen (n ^ 2) (axisPoint n) - axisGreen n| ≤
          C / ((n ^ 2 : ℕ) : ℝ) := by
        simpa [C] using hb'
      have hmul := mul_le_mul_of_nonneg_left hbC (le_of_lt hnpos)
      have hrew : (n : ℝ) * (C / ((n ^ 2 : ℕ) : ℝ)) =
          C * ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by ring
      linarith
    exact hbound
  · simpa [axisGreen, axisPoint] using axis_green_tail

theorem torus_green_axis_error_ratio_bound (r L : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((L n) : ℝ)) atTop atTop →
    Tendsto (fun n : ℕ => ((r n) : ℝ) / ((L n) : ℝ)) atTop (𝓝 0) →
    ∀ᶠ n : ℕ in atTop,
      |((r n) : ℝ) * (torusGreen (L n) (axisPoint (r n)) - axisGreen (r n))| ≤
        (1022 + 10 * torusMidCoeff) * (((r n) : ℝ) / ((L n) : ℝ)) := by
  intro hL hratio
  have hLge : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ ((L n) : ℝ) :=
    hL.eventually (eventually_ge_atTop (4 : ℝ))
  have hrat_small : ∀ᶠ n : ℕ in atTop,
      ((r n) : ℝ) / ((L n) : ℝ) ≤ 1 / 4 :=
    hratio.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hLge, hrat_small] with n hLn hratn
  have hL4 : 4 ≤ L n := by exact_mod_cast hLn
  have hLposN : 0 < L n := by omega
  have hLpos : (0 : ℝ) < (L n) := by exact_mod_cast hLposN
  have hratio_nonneg : 0 ≤ ((r n) : ℝ) / ((L n) : ℝ) := by positivity
  have hr_le : ((r n) : ℝ) ≤ ((L n) : ℝ) / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hratn hLpos.le
    have hleft : (((r n) : ℝ) / ((L n) : ℝ)) * ((L n) : ℝ) = ((r n) : ℝ) := by
      field_simp [hLpos.ne']
    have hright : (1 / 4 : ℝ) * ((L n) : ℝ) = ((L n) : ℝ) / 4 := by ring
    linarith
  have hx : ∀ i : Fin 3, |(axisPoint (r n) i : ℝ)| ≤ ((L n) : ℝ) / 4 := by
    intro i
    unfold axisPoint
    by_cases hi : i = 0
    · simp [hi]
      exact hr_le
    · simp [hi]
      positivity
  have hb := torusGreen_sub_cubicGreen_bound hL4 hx
  have hcubic : cubicGreen (axisPoint (r n)) = axisGreen (r n) := rfl
  have hb' := hb
  rw [hcubic] at hb'
  have hrnonneg : 0 ≤ ((r n) : ℝ) := by positivity
  have habs : |((r n) : ℝ) * (torusGreen (L n) (axisPoint (r n)) - axisGreen (r n))| =
      ((r n) : ℝ) * |torusGreen (L n) (axisPoint (r n)) - axisGreen (r n)| := by
    rw [abs_mul, abs_of_nonneg hrnonneg]
  rw [habs]
  have hmul := mul_le_mul_of_nonneg_left hb' hrnonneg
  have hrew : ((r n) : ℝ) * ((1022 + 10 * torusMidCoeff) / ((L n) : ℝ)) =
      (1022 + 10 * torusMidCoeff) * (((r n) : ℝ) / ((L n) : ℝ)) := by ring
  linarith

theorem torus_green_axis_scaled_error_tendsto_zero (r L : ℕ → ℕ)
    (hL : Tendsto (fun n : ℕ => ((L n) : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => ((r n) : ℝ) / ((L n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      ((r n) : ℝ) * (torusGreen (L n) (axisPoint (r n)) - axisGreen (r n)))
      atTop (𝓝 0) := by
  have hbound := torus_green_axis_error_ratio_bound r L hL hratio
  have hg : Tendsto (fun n : ℕ =>
      (1022 + 10 * torusMidCoeff) * (((r n) : ℝ) / ((L n) : ℝ)))
      atTop (𝓝 0) := by
    simpa using hratio.const_mul (1022 + 10 * torusMidCoeff)
  refine squeeze_zero_norm' (a := fun n : ℕ =>
    (1022 + 10 * torusMidCoeff) * (((r n) : ℝ) / ((L n) : ℝ))) ?_ hg
  filter_upwards [hbound] with n hn
  simpa [Real.norm_eq_abs] using hn

end E8Action.CoulombKernel


