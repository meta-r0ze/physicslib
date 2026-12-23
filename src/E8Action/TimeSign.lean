import E8Action.MaxwellLattice
import PersistenceMechanics.Distinguishability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Persistence picks the sign of time

The D₄ action weighs every direction alike, so a source-free wave obeys `s A'' = k² A` with `s = 1` or
`s = -1` in front of the time part (`ampere_wave_iff`). This file shows which one persists.

* `solution_eq_flow`: the state is the pair (rate, `k` times amplitude). `flow` moves it.
  For `s = 1` it stretches (`cosh`, `sinh`). For `s = -1` it turns (`cos`, `sin`).
* `bounded_iff`: over all signs and sizes `s ≠ 0`, every wave stays bounded exactly when `s < 0`.
* `all_persist_iff`: in the one definition of persistence (`Distinguishability.Persists`), every nonzero
  wave persists in some finite region exactly when `s = -1`.
* `sign_of_persistence`: so the sign named in `MaxwellLattice.LorentzianWickSign` is derived, and
  `real_time_ampere` gives `curl B - ∂₀E = J`.

**Premises.** (1) The field equation is the rule that moves the field forward in time. (2) Time has the
same weight as space up to sign (`s = 1 ∨ s = -1`), which is the D₄ action's isotropy
(`D4Gauge.area_isotropic`). Any other negative `s` also persists and only changes the speed. (3) Every
wave has to persist, not only some: with `s = 1` the exactly decaying waves also stay in a region.
-/

noncomputable section
namespace E8Action.TimeSign
open Real Filter Topology PersistenceMechanics PersistenceMechanics.Distinguishability

/-! ## The wave equation of a standing wave -/

/-- The wave equation of one mode, with sign `s` on the time part and `k` its wave number. -/
def Mode (s k : ℝ) (A A₂ : ℝ → ℝ) : Prop := ∀ t, s * A₂ t = k ^ 2 * A t

section Field
open MaxwellLattice
variable (k : ℝ) (A A₁ A₂ : ℝ → ℝ)

private def pr (i : Fin 4) : V4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- A standing wave along the third axis, with its potential along the first. -/
def wave (μ : Fin 4) (x : V4) : ℝ := if μ = 1 then A (x 0) * cos (k * x 3) else 0

/-- Its first derivative. -/
def waveD (μ : Fin 4) (x : V4) : V4 →L[ℝ] ℝ :=
  if μ = 1 then (A₁ (x 0) * cos (k * x 3)) • pr 0 - (A (x 0) * (k * sin (k * x 3))) • pr 3 else 0

/-- Its second derivative. -/
def waveDD (μ : Fin 4) (x : V4) : V4 →L[ℝ] (V4 →L[ℝ] ℝ) :=
  if μ = 1 then
    ((A₂ (x 0) * cos (k * x 3)) • pr 0 - (A₁ (x 0) * (k * sin (k * x 3))) • pr 3).smulRight (pr 0) -
      ((A₁ (x 0) * (k * sin (k * x 3))) • pr 0 + (A (x 0) * (k * (k * cos (k * x 3)))) • pr 3).smulRight
        (pr 3)
  else 0

/-- The second derivative along two axes. -/
theorem waveDD_basis (x : V4) (μ ν : Fin 4) :
    waveDD k A A₁ A₂ 1 x (basisV μ) (basisV ν) =
      ((if μ = 0 then A₂ (x 0) * cos (k * x 3) else 0) -
        (if μ = 3 then A₁ (x 0) * (k * sin (k * x 3)) else 0)) * (if ν = 0 then 1 else 0) -
      ((if μ = 0 then A₁ (x 0) * (k * sin (k * x 3)) else 0) +
        (if μ = 3 then A (x 0) * (k * (k * cos (k * x 3))) else 0)) * (if ν = 3 then 1 else 0) := by
  simp [waveDD, basisV, pr, Pi.single_apply, eq_comm]

private theorem time_part {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (x : V4) :
    HasFDerivAt (fun y : V4 => f (y 0)) (f' (x 0) • pr 0) x :=
  (h (x 0)).comp_hasFDerivAt x (pr 0).hasFDerivAt

private theorem cos_part (x : V4) :
    HasFDerivAt (fun y : V4 => cos (k * y 3)) ((-(k * sin (k * x 3))) • pr 3) x := by
  have h := ((hasDerivAt_id' (x 3)).const_mul k).cos
  have h' : HasDerivAt (fun u => cos (k * u)) (-(k * sin (k * x 3))) (x 3) := by
    convert h using 1; ring
  exact h'.comp_hasFDerivAt x (pr 3).hasFDerivAt

private theorem sin_part (x : V4) :
    HasFDerivAt (fun y : V4 => k * sin (k * y 3)) ((k * (k * cos (k * x 3))) • pr 3) x := by
  have h := (((hasDerivAt_id' (x 3)).const_mul k).sin).const_mul k
  have h' : HasDerivAt (fun u => k * sin (k * u)) (k * (k * cos (k * x 3))) (x 3) := by
    convert h using 1; ring
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun u => k * sin (k * u)) (f := fun y : V4 => y 3) x h'
    (pr 3).hasFDerivAt

theorem wave_hasFDerivAt (h : ∀ t, HasDerivAt A (A₁ t) t) (μ : Fin 4) (x : V4) :
    HasFDerivAt (wave k A μ) (waveD k A A₁ μ x) x := by
  by_cases hμ : μ = 1
  · subst hμ
    have e : wave k A 1 = fun y => A (y 0) * cos (k * y 3) := by funext y; simp [wave]
    rw [e, waveD, ite_eq_left rfl]
    refine ((time_part h x).mul (cos_part k x)).congr_fderiv ?_
    ext v; simp [pr]; ring
  · have e : wave k A μ = fun _ => 0 := by funext y; simp [wave, hμ]
    rw [e, waveD, ite_eq_right hμ]
    exact hasFDerivAt_const 0 x

theorem waveD_hasFDerivAt (h : ∀ t, HasDerivAt A (A₁ t) t) (h₁ : ∀ t, HasDerivAt A₁ (A₂ t) t)
    (μ : Fin 4) (x : V4) : HasFDerivAt (waveD k A A₁ μ) (waveDD k A A₁ A₂ μ x) x := by
  by_cases hμ : μ = 1
  · subst hμ
    have e : waveD k A A₁ 1 = fun y => (A₁ (y 0) * cos (k * y 3)) • pr 0 -
        (A (y 0) * (k * sin (k * y 3))) • pr 3 := by funext y; simp [waveD]
    rw [e]
    refine ((((time_part h₁ x).mul (cos_part k x)).smul_const (pr 0)).sub
      (((time_part h x).mul (sin_part k x)).smul_const (pr 3))).congr_fderiv ?_
    ext v w; simp [waveDD, pr]; ring
  · have e : waveD k A A₁ μ = fun _ => 0 := by funext y; simp [waveD, hμ]
    rw [e, waveDD, ite_eq_right hμ]
    exact hasFDerivAt_const 0 x

/-- **The signed Ampère law on this wave is the mode equation.** The other components and Gauss's law
hold on their own. -/
theorem ampere_wave (s : ℝ) (x : V4) (i : Fin 3) :
    contAmpereWithSign s (waveD k A A₁) (waveDD k A A₁ A₂) x i =
      if i = 0 then (k ^ 2 * A (x 0) - s * A₂ (x 0)) * cos (k * x 3) else 0 := by
  fin_cases i <;>
    simp [contAmpereWithSign, contCurlB, contFieldDeriv, waveDD, basisV, sp, pr]
  ring

theorem gauss_wave (x : V4) : continuumDivergence (waveD k A A₁) (waveDD k A A₁ A₂) x 0 = 0 := by
  simp [continuumDivergence, contFieldDeriv, Fin.sum_univ_four, waveDD, basisV, pr]

/-- A source-free wave solves the signed Ampère law exactly when its amplitude solves `Mode`. -/
theorem ampere_wave_iff (s : ℝ) :
    (∀ x i, contAmpereWithSign s (waveD k A A₁) (waveDD k A A₁ A₂) x i = 0) ↔ Mode s k A A₂ := by
  constructor
  · intro h t
    have := h (fun j => if j = 0 then t else 0) 0
    rw [ampere_wave] at this
    simp at this
    linarith
  · intro h x i
    rw [ampere_wave]
    split_ifs
    · rw [h (x 0)]; ring
    · rfl

end Field

/-! ## Which signs keep every wave bounded -/

/-- `k² A² - s A'²` never changes. It is positive for every wave only when `s < 0`. -/
theorem charge_const {s k : ℝ} {A A₁ A₂ : ℝ → ℝ} (h : ∀ t, HasDerivAt A (A₁ t) t)
    (h₁ : ∀ t, HasDerivAt A₁ (A₂ t) t) (hm : Mode s k A A₂) (t : ℝ) :
    k ^ 2 * A t ^ 2 - s * A₁ t ^ 2 = k ^ 2 * A 0 ^ 2 - s * A₁ 0 ^ 2 := by
  have d (t : ℝ) : HasDerivAt (fun t => k ^ 2 * A t ^ 2 - s * A₁ t ^ 2) 0 t := by
    refine ((((h t).pow 2).const_mul (k ^ 2)).sub (((h₁ t).pow 2).const_mul s)).congr_deriv ?_
    have := hm t
    push_cast
    linear_combination (-2 * A₁ t) * this
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0

/-- **Every wave stays bounded exactly when time enters with the opposite sign.** -/
theorem bounded_iff {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    (∀ A A₁ A₂ : ℝ → ℝ, (∀ t, HasDerivAt A (A₁ t) t) → (∀ t, HasDerivAt A₁ (A₂ t) t) →
      Mode s k A A₂ → ∃ M, ∀ t, 0 ≤ t → |A t| ≤ M) ↔ s < 0 := by
  constructor
  · intro H
    by_contra hn
    have hp : 0 < s := lt_of_le_of_ne (not_lt.mp hn) hs.symm
    set l := |k| / √s with hl
    have l0 : 0 < l := div_pos (abs_pos.mpr hk) (sqrt_pos.mpr hp)
    have l2 : s * l ^ 2 = k ^ 2 := by
      rw [hl, div_pow, sq_abs, sq_sqrt hp.le]; field_simp
    have e (c t : ℝ) : HasDerivAt (fun t => c * exp (l * t)) (c * l * exp (l * t)) t := by
      convert (((hasDerivAt_id' t).const_mul l).exp).const_mul c using 1; ring
    obtain ⟨M, hM⟩ := H (fun t => 1 * exp (l * t)) (fun t => 1 * l * exp (l * t))
      (fun t => 1 * l * l * exp (l * t)) (e 1) (e (1 * l)) (fun t => by
        linear_combination exp (l * t) * l2)
    have t0 : 0 ≤ |M| / l := by positivity
    have := hM (|M| / l) t0
    rw [one_mul, abs_of_pos (exp_pos _), mul_div_cancel₀ _ l0.ne'] at this
    linarith [add_one_le_exp |M|, le_abs_self M]
  · intro hn A A₁ A₂ h h₁ hm
    refine ⟨√(A 0 ^ 2 - s * A₁ 0 ^ 2 / k ^ 2), fun t _ => abs_le_sqrt ?_⟩
    have c := charge_const h h₁ hm t
    have k2 : 0 < k ^ 2 := by positivity
    have : k ^ 2 * A t ^ 2 ≤ k ^ 2 * (A 0 ^ 2 - s * A₁ 0 ^ 2 / k ^ 2) := by
      rw [mul_sub, mul_div_cancel₀ _ k2.ne']
      nlinarith [sq_nonneg (A₁ t)]
    exact le_of_mul_le_mul_left this k2

/-! ## The state of a wave, tick by tick -/

/-- The state of a wave: its rate and `k` times its amplitude, after a phase `θ = k t`. -/
def flow (s θ : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  if s = 1 then (cosh θ * a.1 + sinh θ * a.2, sinh θ * a.1 + cosh θ * a.2)
  else (cos θ * a.1 - sin θ * a.2, sin θ * a.1 + cos θ * a.2)

/-- **Every solution moves by `flow`.** -/
theorem solution_eq_flow {s k : ℝ} (hs : s = 1 ∨ s = -1) {A A₁ A₂ : ℝ → ℝ}
    (h : ∀ t, HasDerivAt A (A₁ t) t) (h₁ : ∀ t, HasDerivAt A₁ (A₂ t) t) (hm : Mode s k A A₂) (t : ℝ) :
    (A₁ t, k * A t) = flow s (k * t) (A₁ 0, k * A 0) := by
  have lin (t : ℝ) : HasDerivAt (fun t => k * t) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  rcases hs with rfl | rfl
  · have hA (t : ℝ) : A₂ t = k ^ 2 * A t := by linarith [hm t]
    have u := is_const_of_deriv_eq_zero
      (f := fun t => cosh (k * t) * A₁ t - sinh (k * t) * (k * A t))
      (fun t => ((((lin t).cosh.mul (h₁ t)).sub ((lin t).sinh.mul ((h t).const_mul k)))).differentiableAt)
      (fun t => by
        refine ((((lin t).cosh.mul (h₁ t)).sub ((lin t).sinh.mul ((h t).const_mul k)))).deriv.trans ?_
        rw [hA]; ring) t 0
    have v := is_const_of_deriv_eq_zero
      (f := fun t => cosh (k * t) * (k * A t) - sinh (k * t) * A₁ t)
      (fun t => ((((lin t).cosh.mul ((h t).const_mul k)).sub ((lin t).sinh.mul (h₁ t)))).differentiableAt)
      (fun t => by
        refine ((((lin t).cosh.mul ((h t).const_mul k)).sub ((lin t).sinh.mul (h₁ t)))).deriv.trans ?_
        rw [hA]; ring) t 0
    simp only [mul_zero, cosh_zero, sinh_zero, one_mul, zero_mul, sub_zero] at u v
    have c := cosh_sq_sub_sinh_sq (k * t)
    rw [flow, ite_eq_left rfl, Prod.mk.injEq]
    constructor
    · linear_combination (-A₁ t) * c + cosh (k * t) * u + sinh (k * t) * v
    · linear_combination (-(k * A t)) * c + sinh (k * t) * u + cosh (k * t) * v
  · have hA (t : ℝ) : A₂ t = -(k ^ 2 * A t) := by linarith [hm t]
    have u := is_const_of_deriv_eq_zero
      (f := fun t => cos (k * t) * A₁ t + sin (k * t) * (k * A t))
      (fun t => ((((lin t).cos.mul (h₁ t)).add ((lin t).sin.mul ((h t).const_mul k)))).differentiableAt)
      (fun t => by
        refine ((((lin t).cos.mul (h₁ t)).add ((lin t).sin.mul ((h t).const_mul k)))).deriv.trans ?_
        rw [hA]; ring) t 0
    have v := is_const_of_deriv_eq_zero
      (f := fun t => cos (k * t) * (k * A t) - sin (k * t) * A₁ t)
      (fun t => ((((lin t).cos.mul ((h t).const_mul k)).sub ((lin t).sin.mul (h₁ t)))).differentiableAt)
      (fun t => by
        refine ((((lin t).cos.mul ((h t).const_mul k)).sub ((lin t).sin.mul (h₁ t)))).deriv.trans ?_
        rw [hA]; ring) t 0
    simp only [mul_zero, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero] at u v
    have c := cos_sq_add_sin_sq (k * t)
    rw [flow, ite_eq_right (by norm_num), Prod.mk.injEq]
    constructor
    · linear_combination (-A₁ t) * c + cos (k * t) * u - sin (k * t) * v
    · linear_combination (-(k * A t)) * c + sin (k * t) * u + cos (k * t) * v

/-- A finite region of states. -/
def within (R : ℝ) (a : ℝ × ℝ) : Prop := |a.1| ≤ R ∧ |a.2| ≤ R

private def size (a : ℝ × ℝ) : ℝ := a.1 ^ 2 + a.2 ^ 2

private theorem size_turn (θ : ℝ) (a : ℝ × ℝ) : size (flow (-1) θ a) = size a := by
  simp only [size, flow, ite_eq_right (show ¬(-1 : ℝ) = 1 by norm_num)]
  linear_combination (a.1 ^ 2 + a.2 ^ 2) * cos_sq_add_sin_sq θ

private theorem turn_injective (θ : ℝ) : Function.Injective (flow (-1) θ) := by
  intro a b h
  simp only [flow, ite_eq_right (show ¬(-1 : ℝ) = 1 by norm_num), Prod.mk.injEq] at h
  have c := cos_sq_add_sin_sq θ
  ext
  · linear_combination (b.1 - a.1) * c + cos θ * h.1 + sin θ * h.2
  · linear_combination (b.2 - a.2) * c - sin θ * h.1 + cos θ * h.2

private theorem turn_moves {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) {a : ℝ × ℝ} (ha : size a ≠ 0) :
    flow (-1) θ a ≠ a := by
  intro h
  simp only [flow, ite_eq_right (show ¬(-1 : ℝ) = 1 by norm_num), Prod.ext_iff] at h
  have c := cos_sq_add_sin_sq θ
  have hc : cos θ ≠ 1 := fun e =>
    h0.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) h1).mp e)
  have : (1 - cos θ) * size a = 0 := by
    unfold size
    linear_combination (-a.1) * h.1 - a.2 * h.2
  rcases mul_eq_zero.mp this with e | e
  · exact hc (by linarith)
  · exact ha e

private theorem stretch_iterate (θ : ℝ) (n : ℕ) :
    (flow 1 θ)^[n] (1, 1) = (exp θ ^ n, exp θ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [flow, ite_true, Prod.mk.injEq]
    constructor <;> rw [pow_succ, ← cosh_add_sinh θ] <;> ring

/-- **Persistence picks the sign.** Take a tick of phase `θ`, less than a full turn. Every nonzero wave
persists in some finite region that holds its start exactly when `s = -1`. -/
theorem all_persist_iff {s θ : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 < θ) (h1 : θ < 2 * π) :
    (∀ a : ℝ × ℝ, a ≠ 0 → ∃ R, within R a ∧ Persists (within R) (flow s θ) a) ↔ s = -1 := by
  constructor
  · intro H
    rcases hs with rfl | hs
    · obtain ⟨R, hR, P⟩ := H (1, 1) (by simp)
      have hR0 : 0 ≤ R := (abs_nonneg _).trans hR.1
      have inside (n : ℕ) : exp θ ^ n ≤ R := by
        have := P 0 (by simpa [within] using hR0) (by simp [Prod.ext_iff]) .finiteness _
          ((reached_iff _ _ _ _).mpr ⟨n, rfl⟩)
        have h2 : |((flow 1 θ)^[n] (1, 1)).1| ≤ R := this.1
        rw [stretch_iterate] at h2
        exact (le_abs_self _).trans h2
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_exp_iff.mpr h0)
      exact absurd (inside n) (not_le.mpr hn)
    · exact hs
  · rintro rfl a ha
    have hsz : size a ≠ 0 := by
      intro e
      unfold size at e
      apply ha
      ext <;> simp <;> nlinarith [sq_nonneg a.1, sq_nonneg a.2]
    have keep (n : ℕ) : size ((flow (-1) θ)^[n] a) = size a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', size_turn, ih]
    have near {b : ℝ × ℝ} (hb : size b = size a) : within (√(size a)) b := by
      constructor <;> apply abs_le_sqrt <;> rw [← hb] <;> unfold size <;>
        nlinarith [sq_nonneg b.1, sq_nonneg b.2]
    refine ⟨√(size a), near rfl, fun b _ hba c x hx => ?_⟩
    obtain ⟨n, rfl⟩ := (reached_iff _ _ _ _).mp hx
    cases c with
    | finiteness => exact near (keep n)
    | conservation => exact fun e => hba ((turn_injective θ).iterate n e).symm
    | causality => exact turn_moves h0 h1 (by rw [keep]; exact hsz)

/-- **The sign of time is derived**: it is the sign `MaxwellLattice` names. -/
theorem sign_of_persistence {s θ : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 < θ) (h1 : θ < 2 * π)
    (H : ∀ a : ℝ × ℝ, a ≠ 0 → ∃ R, within R a ∧ Persists (within R) (flow s θ) a) :
    MaxwellLattice.LorentzianWickSign s :=
  (all_persist_iff hs h0 h1).mp H

/-- **Ampère's law in real time**, from persistence: `J = curl B - ∂₀E`. -/
theorem real_time_ampere {s θ : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 < θ) (h1 : θ < 2 * π)
    (H : ∀ a : ℝ × ℝ, a ≠ 0 → ∃ R, within R a ∧ Persists (within R) (flow s θ) a)
    (da : Fin 4 → MaxwellLattice.V4 → MaxwellLattice.V4 →L[ℝ] ℝ)
    (dda : Fin 4 → MaxwellLattice.V4 → (MaxwellLattice.V4 →L[ℝ] (MaxwellLattice.V4 →L[ℝ] ℝ)))
    (x : MaxwellLattice.V4) (J : Fin 4 → ℝ)
    (hJ : ∀ i, J (MaxwellLattice.sp i) = MaxwellLattice.contAmpereWithSign s da dda x i) (i : Fin 3) :
    J (MaxwellLattice.sp i) = MaxwellLattice.contCurlB da dda x i -
      MaxwellLattice.contFieldDeriv da dda x (MaxwellLattice.sp i) 0 0 :=
  MaxwellLattice.real_time_ampere_of_lorentzian_sign s (sign_of_persistence hs h0 h1 H) da dda x J hJ i

end E8Action.TimeSign
