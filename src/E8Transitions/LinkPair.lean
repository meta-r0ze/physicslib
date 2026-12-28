import E8Transitions.MovingLights
import E8Transitions.SecondOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The coupling of the links in the world of light and pairs that move

`MovingLights` has light and pairs that move in one pulse, with a coupling that is given. `SecondOrder.onLinks` has the coupling of the links. This module puts the second into the first.

**1. The coupling is one number.** Each momentum `q` has two upper spins and two lower ones (`upper`, `lower`; `upper_wave`, `lower_wave`, `upper_unit`, `lower_unit`).
* `closed`: two waves of light with `y` and `z` turn the spin in two ways only.
* `coupling_is`: **so each lower spin goes to one upper spin, and both with the same number** `i · value`. It holds for each momentum of light and pair, also where the bills do not agree.
* `value_at_rest`: **the number is not zero for a pair near rest**, for each light with a momentum between `0` and `π` and the rate `r` between `0` and `2m`.

**2. It is smooth** (`pull_smooth`), in the momentum of the pair and of the light and in the rate of the light, as long as the state between is off its bill. `pull` is the coupling on such a range, and `pull_is` says that there it is that of the links.

**3. In the pulse.** `links_make_pairs`: **there are two waves of light, with no matter at all, a part of which ends as a pair that never comes back. The coupling is that of the links, and nothing is given but its size.** `room`: such a range is there for each rate of light between `0` and `2m`.

**Limits.** Light and pair move along one axis with no momentum in all, and the light has the polarizations `y` and `z`. The rate of a record of the pair is less than `m` away from that of a wave of light, so it is slow. That an event is there is said for pairs near rest, with some packet of light, and not for each packet. The new names of `SecondOrder` are used for the states, and the third power of one unit is left out. Its size over many ticks is not bounded. The bill of the light is any continuous rate in the range. The bill of matter alone has no shift by its own light.
-/

noncomputable section
namespace E8Transitions.LinkPair
open Matrix E8Action ConcreteFermion RootHop SilentPair SecondOrder MovingLights InSpace OutForGood
open Filter Topology MeasureTheory

/-! ## 1. One number -/

/-- The odd part of the hop. -/
def odd (q : ℝ) : ℝ := 4 * Real.sqrt 2 * Real.sin q
/-- The even part. -/
def evn (m q : ℝ) : ℝ := m + 8 * (1 - Real.cos q)

theorem lift_is (m q : ℝ) : lift 1 m (K q) = evn m q := by
  simp [lift, K, SilentLight.six, Fin.sum_univ_succ, evn]; ring

theorem H_is (m q : ℝ) : H m q = (odd q : ℂ) • alpha 0 + (evn m q : ℂ) • beta := by rw [axis_H, lift_is]; rfl

theorem evn_pos {m : ℝ} (hm : 0 < m) (q : ℝ) : 0 < evn m q := by have := Real.cos_le_one q; unfold evn; linarith

theorem omega_square (m q : ℝ) : omega m q ^ 2 = odd q ^ 2 + evn m q ^ 2 := by
  rw [OpenRoom.axis_rate, OpenRoom.square, Real.sq_sqrt (by positivity), odd, evn, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem omega_pos {m : ℝ} (hm : 0 < m) (q : ℝ) : 0 < omega m q := by rw [OpenRoom.axis_rate]; exact Real.sqrt_pos.2 (OpenRoom.square_pos hm q)

/-- The size that makes a wave one. -/
def size (m q : ℝ) : ℝ := (Real.sqrt (4 * omega m q * (omega m q + evn m q)))⁻¹

theorem size_square {m : ℝ} (hm : 0 < m) (q : ℝ) : size m q ^ 2 * (4 * omega m q * (omega m q + evn m q)) = 1 := by
  have p : 0 < 4 * omega m q * (omega m q + evn m q) := by have := omega_pos hm q; have := evn_pos hm q; positivity
  rw [size, inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']

/-- The two upper waves at a momentum. -/
def upper (m q : ℝ) (s : Fin 2) : Fin 4 → ℂ := fun i => ((size m q * (![![omega m q + evn m q, odd q, omega m q + evn m q, -odd q], ![odd q, omega m q + evn m q, -odd q, omega m q + evn m q]] s i) : ℝ) : ℂ)
/-- The two lower waves at a momentum. -/
def lower (m q : ℝ) (s : Fin 2) : Fin 4 → ℂ := fun i => ((size m q * (![![omega m q + evn m q, -odd q, -(omega m q + evn m q), -odd q], ![-odd q, omega m q + evn m q, -odd q, -(omega m q + evn m q)]] s i) : ℝ) : ℂ)

theorem upper_wave (m q : ℝ) (s : Fin 2) : H m q *ᵥ upper m q s = (omega m q : ℂ) • upper m q s := by
  have h : (omega m q : ℂ) ^ 2 = odd q ^ 2 + evn m q ^ 2 := by exact_mod_cast omega_square m q
  rw [H_is]
  funext i
  fin_cases s <;> fin_cases i <;> simp [upper, alpha, beta, mulVec, dotProduct, Fin.sum_univ_four] <;> first | ring1 | linear_combination (-(size m q : ℂ)) * h

theorem lower_wave (m q : ℝ) (s : Fin 2) : H m q *ᵥ lower m q s = (-omega m q : ℂ) • lower m q s := by
  have h : (omega m q : ℂ) ^ 2 = odd q ^ 2 + evn m q ^ 2 := by exact_mod_cast omega_square m q
  rw [H_is]
  funext i
  fin_cases s <;> fin_cases i <;> simp [lower, alpha, beta, mulVec, dotProduct, Fin.sum_univ_four] <;> first | ring1 | linear_combination ((size m q : ℂ)) * h | linear_combination (-(size m q : ℂ)) * h

theorem upper_unit {m : ℝ} (hm : 0 < m) (q : ℝ) (s t : Fin 2) : star (upper m q s) ⬝ᵥ upper m q t = if s = t then 1 else 0 := by
  have h : (omega m q : ℂ) ^ 2 = odd q ^ 2 + evn m q ^ 2 := by exact_mod_cast omega_square m q
  have n : (size m q : ℂ) ^ 2 * (4 * omega m q * (omega m q + evn m q)) = 1 := by exact_mod_cast size_square hm q
  fin_cases s <;> fin_cases t <;> simp [upper, dotProduct, Fin.sum_univ_four] <;> first | ring1 | linear_combination n - 2 * (size m q : ℂ) ^ 2 * h

theorem lower_unit {m : ℝ} (hm : 0 < m) (q : ℝ) (s t : Fin 2) : star (lower m q s) ⬝ᵥ lower m q t = if s = t then 1 else 0 := by
  have h : (omega m q : ℂ) ^ 2 = odd q ^ 2 + evn m q ^ 2 := by exact_mod_cast omega_square m q
  have n : (size m q : ℂ) ^ 2 * (4 * omega m q * (omega m q + evn m q)) = 1 := by exact_mod_cast size_square hm q
  fin_cases s <;> fin_cases t <;> simp [lower, dotProduct, Fin.sum_univ_four] <;> first | ring1 | linear_combination n - 2 * (size m q : ℂ) ^ 2 * h

/-- The gap of the state between, squared. -/
def gap (m q p r : ℝ) : ℝ := (omega m q - r) ^ 2 - omega m p ^ 2

/-- The odd part and the even part of what the two orders do, with `J` for one over a gap. -/
def oddOf (J : ℝ → ℝ) (q k : ℝ) : ℝ := A (2 * q + k) ^ 2 * J (q + k) * odd (q + k) - A (2 * q - k) ^ 2 * J (q - k) * odd (q - k)
def evnOf (m : ℝ) (J : ℝ → ℝ) (q k : ℝ) : ℝ := A (2 * q + k) ^ 2 * J (q + k) * evn m (q + k) - A (2 * q - k) ^ 2 * J (q - k) * evn m (q - k)

/-- The one number of the coupling. -/
def valueOf (m : ℝ) (J : ℝ → ℝ) (q k : ℝ) : ℝ := (oddOf J q k * evn m q - evnOf m J q k * odd q) / omega m q

def value (m q k r : ℝ) : ℝ := valueOf m (fun p => (gap m q p r)⁻¹) q k

private theorem p1 : alpha 2 * alpha 0 * alpha 1 = Complex.I • gamma := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, gamma]
private theorem p2 : alpha 1 * alpha 0 * alpha 2 = -(Complex.I • gamma) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, gamma]
private theorem p3 : alpha 1 * beta * alpha 2 = -(alpha 2 * beta * alpha 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, beta]

/-- **Two ways to turn the spin**, and no more. -/
theorem closed (m q k r : ℝ) : onLinks m q k r = (Complex.I * (oddOf (fun p => (gap m q p r)⁻¹) q k : ℝ)) • gamma + ((evnOf m (fun p => (gap m q p r)⁻¹) q k : ℝ) : ℂ) • (alpha 2 * beta * alpha 1) := by
  rw [onLinks, no_contact, (transverse _).1, (transverse _).2, (transverse _).1, (transverse _).2, between, between, H_is, H_is]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, p1, p2, p3, zero_add, oddOf, evnOf, gap]
  push_cast
  module

/-- **Each lower spin goes to one upper spin, with one number for both.** -/
theorem coupling_is {m : ℝ} (hm : 0 < m) (q k r : ℝ) (s t : Fin 2) : star (upper m q s) ⬝ᵥ (onLinks m q k r *ᵥ lower m q t) = if s = t then Complex.I * (value m q k r : ℝ) else 0 := by
  have w0 : (omega m q : ℂ) ≠ 0 := by exact_mod_cast (omega_pos hm q).ne'
  have h : (omega m q : ℂ) ^ 2 = odd q ^ 2 + evn m q ^ 2 := by exact_mod_cast omega_square m q
  have n : (size m q : ℂ) ^ 2 * (4 * omega m q * (omega m q + evn m q)) = 1 := by exact_mod_cast size_square hm q
  rw [closed, value, valueOf]
  generalize oddOf _ q k = a
  generalize evnOf m _ q k = b
  have key : (Complex.I * (((a * evn m q - b * odd q) / omega m q : ℝ) : ℂ)) = Complex.I * (size m q : ℂ) ^ 2 * (4 * (omega m q + evn m q)) * (a * evn m q - b * odd q) := by
    push_cast; field_simp; linear_combination (-(a * evn m q - b * odd q : ℂ)) * n
  rw [key]
  fin_cases s <;> fin_cases t <;> simp [upper, lower, alpha, beta, gamma, mulVec, dotProduct, Fin.sum_univ_four] <;> first | ring1 | linear_combination (2 * Complex.I * (size m q : ℂ) ^ 2 * a) * h

/-- **Not zero for a pair at rest.** -/
theorem value_at_rest {m k r : ℝ} (hm : 0 < m) (hk : 0 < k) (hp : k < Real.pi) (r0 : 0 < r) (r1 : r < 2 * m) : value m 0 k r ≠ 0 := by
  have o0 : omega m 0 = m := by
    have := omega_square m 0
    simp only [odd, evn, Real.sin_zero, Real.cos_zero, mul_zero, sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
    exact (sq_eq_sq₀ (omega_pos hm 0).le hm.le).1 this
  have g0 : gap m 0 k r ≠ 0 := sub_ne_zero.2 (stays_off hm (by rw [o0, abs_lt]; constructor <;> linarith))
  have s : 0 < odd k := by unfold odd; have := Real.sin_pos_of_pos_of_lt_pi hk hp; positivity
  have a : 0 < A k := by
    have := Real.cos_pos_of_mem_Ioo (show k / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    unfold A; positivity
  have e : value m 0 k r = 2 * A k ^ 2 * (gap m 0 k r)⁻¹ * odd k := by
    have a' : A (-k) = A k := by simp [A, neg_div]
    have g' : gap m 0 (-k) r = gap m 0 k r := by rw [gap, gap, same_rate]
    have s' : odd (-k) = -odd k := by simp [odd]
    simp only [value, valueOf, oddOf, evnOf, mul_zero, zero_add, zero_sub, a', g', s', o0]
    simp only [odd, evn, Real.sin_zero, Real.cos_zero, mul_zero, sub_self, add_zero, sub_zero]
    field_simp; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 a.ne')) (inv_ne_zero g0)) s.ne'

/-! ## 2. Smooth -/

/-- Zero on a range, and more than zero outside of it. -/
def outside (lo hi x : ℝ) : ℝ := expNegInvGlue (x - hi) + expNegInvGlue (lo - x)

theorem outside_nonneg (lo hi x : ℝ) : 0 ≤ outside lo hi x := add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem outside_zero {lo hi x : ℝ} : outside lo hi x = 0 ↔ x ∈ Set.Icc lo hi := by
  rw [outside, add_eq_zero_iff_of_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _), expNegInvGlue.zero_iff_nonpos, expNegInvGlue.zero_iff_nonpos, Set.mem_Icc]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- A pair of momenta in `[0, hi]` and light of a rate in `[r₀, r₁]`, such that the state between is off its bill. -/
def Off (m hi r₀ r₁ : ℝ) : Prop := ∀ q ∈ Set.Icc 0 hi, ∀ r ∈ Set.Icc r₀ r₁, |omega m q - r| < m

/-- One over the gap on the range, and something smooth outside of it. -/
def oneOver (m hi r₀ r₁ q r p : ℝ) : ℝ := gap m q p r / (gap m q p r ^ 2 + (outside 0 hi q + outside r₀ r₁ r))

/-- **The coupling of the links on the range**, for one unit of light in each of the waves. `z = (q, k, r)`. -/
def pull (m hi r₀ r₁ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ := valueOf m (oneOver m hi r₀ r₁ z.1 z.2.2) z.1 z.2.1

theorem pull_is {m hi r₀ r₁ q r : ℝ} (hq : q ∈ Set.Icc 0 hi) (hr : r ∈ Set.Icc r₀ r₁) (k : ℝ) : pull m hi r₀ r₁ (q, k, r) = value m q k r := by
  have e : oneOver m hi r₀ r₁ q r = fun p => (gap m q p r)⁻¹ := by
    funext p
    rw [oneOver, outside_zero.2 hq, outside_zero.2 hr, add_zero, add_zero]
    by_cases h : gap m q p r = 0
    · simp [h]
    · field_simp
  rw [pull, value, e]

theorem omega_smooth {m : ℝ} (hm : 0 < m) : ContDiff ℝ (⊤ : ℕ∞) (omega m) := by
  have e : omega m = fun q => Real.sqrt (odd q ^ 2 + evn m q ^ 2) := by
    funext q; rw [← omega_square, Real.sqrt_sq (omega_pos hm q).le]
  rw [e]
  refine ContDiff.sqrt (by unfold odd evn; fun_prop) fun q => ?_
  have := evn_pos hm q; positivity

theorem oneOver_smooth {m hi r₀ r₁ : ℝ} (hm : 0 < m) (off : Off m hi r₀ r₁) {p : ℝ × ℝ × ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) : ContDiff ℝ (⊤ : ℕ∞) fun z => oneOver m hi r₀ r₁ z.1 z.2.2 (p z) := by
  have g : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℝ × ℝ => gap m z.1 (p z) z.2.2 := by
    have a := (omega_smooth hm).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    have b := (omega_smooth hm).comp hp
    simp only [Function.comp_def] at a b
    unfold gap; fun_prop
  have o : ∀ lo hi : ℝ, ContDiff ℝ (⊤ : ℕ∞) (outside lo hi) := fun lo hi => by
    have c : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
    exact (c.comp (contDiff_id.sub contDiff_const)).add (c.comp (contDiff_const.sub contDiff_id))
  have o1 := (o 0 hi).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have o2 := (o r₀ r₁).comp ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)))
  refine g.div ((g.pow 2).add (o1.add o2)) fun z => ?_
  have n1 := outside_nonneg 0 hi z.1
  have n2 := outside_nonneg r₀ r₁ z.2.2
  change gap m z.1 (p z) z.2.2 ^ 2 + (outside 0 hi z.1 + outside r₀ r₁ z.2.2) ≠ 0
  intro h
  have s0 := sq_nonneg (gap m z.1 (p z) z.2.2)
  have h1 : outside 0 hi z.1 = 0 := by linarith
  have h2 : outside r₀ r₁ z.2.2 = 0 := by linarith
  have h3 : gap m z.1 (p z) z.2.2 ^ 2 = 0 := by linarith
  exact sub_ne_zero.2 (stays_off hm (off _ (outside_zero.1 h1) _ (outside_zero.1 h2))) (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- **The coupling of the links is smooth**, in all that it depends on. -/
theorem pull_smooth {m hi r₀ r₁ : ℝ} (hm : 0 < m) (off : Off m hi r₀ r₁) : ContDiff ℝ (⊤ : ℕ∞) (pull m hi r₀ r₁) := by
  have a := oneOver_smooth hm off (p := fun z => z.1 + z.2.1) (by fun_prop)
  have b := oneOver_smooth hm off (p := fun z => z.1 - z.2.1) (by fun_prop)
  have w := (omega_smooth hm).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  refine ContDiff.div ?_ w fun z => (omega_pos hm z.1).ne'
  unfold oddOf evnOf A odd evn
  fun_prop

/-- **There is such a range** for each rate of light between `0` and `2m`. -/
theorem room {m r : ℝ} (hm : 0 < m) (r0 : 0 < r) (r1 : r < 2 * m) : ∃ hi, 0 < hi ∧ hi < Real.pi ∧ ∃ r₀ r₁, r₀ < r ∧ r < r₁ ∧ 0 < r₀ ∧ r₁ < 2 * m ∧ Off m hi r₀ r₁ := by
  have o0 : omega m 0 = m := by
    have := omega_square m 0
    simp only [odd, evn, Real.sin_zero, Real.cos_zero, mul_zero, sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
    exact (sq_eq_sq₀ (omega_pos hm 0).le hm.le).1 this
  obtain ⟨e, e0, e1, e2⟩ : ∃ e, 0 < e ∧ 2 * e < r ∧ 2 * e < 2 * m - r := ⟨min r (2 * m - r) / 4, by have := lt_min r0 (sub_pos.2 r1); positivity, by have := min_le_left r (2 * m - r); linarith, by have := min_le_right r (2 * m - r); linarith⟩
  obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 (omega_smooth hm).continuous.continuousAt e e0
  refine ⟨min (d / 2) 1, by positivity, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), r - e, r + e, by linarith, by linarith, by linarith, by linarith, fun q hq s hs => ?_⟩
  have c := hd (x := q) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1]; linarith [hq.2, min_le_left (d / 2) (1 : ℝ)])
  rw [Real.dist_eq, o0, abs_lt] at c
  rw [abs_lt]; constructor <;> linarith [c.1, c.2, hs.1, hs.2]

/-! ## 3. In the pulse -/

/-- A band of momenta of light sees each open part. -/
theorem band_sees {c d : ℝ} (h : c < d) : (evenly c d).IsOpenPosMeasure := ⟨fun U hU ne => by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨x, hx⟩ := ne
  rw [evenly, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Subtype.image_preimage_coe]
  have cl : (x : ℝ) ∈ closure (Set.Ioo c d) := by rw [closure_Ioo h.ne]; exact x.2
  obtain ⟨y, yV, yI⟩ := mem_closure_iff.1 cl V hV hx
  refine ((IsOpen.measure_pos volume (hV.inter isOpen_Ioo) ⟨y, yV, yI⟩).trans_le (measure_mono ?_)).ne'
  exact fun z hz => ⟨Set.Ioo_subset_Icc_self hz.2, hz.1⟩⟩

/-- The spins of the record and of the empty place. -/
abbrev Spins := Fin 2 × Fin 2

/-- The coupling for the pair with the momentum `q` and two spins, and the light of the momentum `w.1`. `x` is its size. -/
def pullAt (m hi r₀ r₁ x : ℝ) {c d : ℝ} (rate : ℝ → ℝ) (q : ℝ) (w : Band c d × Spins) : ℂ :=
  if w.2.1 = w.2.2 then x * (Complex.I * (pull m hi r₀ r₁ (q, w.1, rate w.1) : ℝ)) else 0

/-- **It is that of the links.** -/
theorem pullAt_is {m hi r₀ r₁ : ℝ} (hm : 0 < m) (x : ℝ) {c d : ℝ} {rate : ℝ → ℝ} (inside : ∀ k ∈ Set.Icc c d, rate k ∈ Set.Icc r₀ r₁) {q : ℝ} (hq : q ∈ Set.Icc 0 hi) (w : Band c d × Spins) :
    pullAt m hi r₀ r₁ x rate q w = x * (star (upper m q w.2.1) ⬝ᵥ (onLinks m q w.1 (rate w.1) *ᵥ lower m q w.2.2)) := by
  rw [pullAt, coupling_is hm, pull_is hq (inside _ w.1.2)]
  split_ifs <;> simp

theorem by_spin {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F] {f : ℝ → Y × Spins → F} (h : ∀ s, Continuous fun z : ℝ × Y => f z.1 (z.2, s)) : Continuous fun z : ℝ × Y × Spins => f z.1 z.2 := by
  have a : Continuous fun z : (ℝ × Y) × Spins => f z.1.1 (z.1.2, z.2) := continuous_prod_of_discrete_right.2 h
  exact a.comp (by fun_prop : Continuous fun z : ℝ × Y × Spins => ((z.1, z.2.1), z.2.2))

theorem pullAt_continuous {m hi r₀ r₁ : ℝ} (hm : 0 < m) (off : Off m hi r₀ r₁) (x : ℝ) {c d : ℝ} {rate : ℝ → ℝ} (cr : Continuous rate) :
    Continuous fun z : ℝ × Band c d × Spins => pullAt m hi r₀ r₁ x rate z.1 z.2 := by
  refine by_spin fun s => ?_
  unfold pullAt
  have := (pull_smooth hm off).continuous
  by_cases e : s.1 = s.2
  · simp only [e, ite_true]; fun_prop
  · simp only [e, ite_false]; fun_prop

/-- **Two waves of light on the links, and a pair that leaves for good.** The light has any momenta in `[c, d]`, each with the rate `rate`. The pair has any momenta in `[0, hi]` and any spins. The coupling is that of the links (`pullAt_is`), with the size `x`. -/
theorem links_make_pairs {m hi r₀ r₁ x : ℝ} (hm : 0 < m) (h0 : 0 < hi) (h1 : hi < Real.pi) (off : Off m hi r₀ r₁) (r0 : 0 < r₀) (r1 : r₁ < 2 * m) (hx : x ≠ 0)
    {c d : ℝ} (cd : c < d) {k₀ : ℝ} (hk : k₀ ∈ Set.Icc c d) (k0 : 0 < k₀) (kp : k₀ < Real.pi) {rate : ℝ → ℝ} (cr : Continuous rate) (inside : ∀ k ∈ Set.Icc c d, rate k ∈ Set.Icc r₀ r₁) :
    ∃ (cE : Continuous fun z : ℝ × Spins => ((2 * omega m z.1 : ℝ) : ℂ)) (g : ℝ → Spins → ℂ) (cg : Continuous fun z : ℝ × Spins => g z.1 z.2) (l : Pair (evenly c d)), l ≠ 0 ∧ ∃ t₀ : ℝ,
      Tendsto (fun t => inner ℂ (turn (apart2 (evenly c d) (All 0 hi Measure.count) ⟨fun k => ((2 * rate k : ℝ) : ℂ), by fun_prop⟩ (onAll (fun q _ => ((2 * omega m q : ℝ) : ℂ)) cE) +
          meet2 (down (coupling Measure.count (pullAt m hi r₀ r₁ x rate) (pullAt_continuous hm off x cr)))) t (WithLp.toLp 2 (l, 0) : Both (evenly c d) (All 0 hi Measure.count)))
        (goes_off (onAll (fun q _ => ((2 * omega m q : ℝ) : ℂ)) cE) (onAll g cg) (t + t₀))) atTop (𝓝 ((‖l‖ ^ 2 : ℝ) : ℂ)) := by
  have := band_sees cd
  have ps := pull_smooth hm off
  -- the packet: near rest, where the coupling is not zero
  have hr := inside k₀ hk
  have ne : pull m hi r₀ r₁ (0, k₀, rate k₀) ≠ 0 := by
    rw [pull_is ⟨le_rfl, h0.le⟩ hr]
    exact value_at_rest hm k0 kp (r0.trans_le hr.1) (hr.2.trans_lt r1)
  have line : Continuous fun q : ℝ => pull m hi r₀ r₁ (q, k₀, rate k₀) := ps.continuous.comp (by fun_prop)
  obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 (line.continuousAt.eventually_ne ne)
  obtain ⟨b, b0, bh, be⟩ : ∃ b, 0 < b ∧ b ≤ hi ∧ b < e := ⟨min hi (e / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  let f : ContDiffBump (2 * b / 3) := ⟨b / 6, b / 3, by positivity, by linarith⟩
  have fs : ContDiff ℝ (⊤ : ℕ∞) f := f.contDiff
  have f0 : ∀ q, q ∉ Set.Ioo (b / 3) b → f q = 0 := fun q hq => f.zero_of_le_dist (by
    change b / 3 ≤ dist q (2 * b / 3)
    by_contra h
    rw [not_le, Real.dist_eq, abs_lt] at h
    exact hq ⟨by linarith [h.1], by linarith [h.2]⟩)
  let u : ℝ → ℝ := fun q => pull m hi r₀ r₁ (q, k₀, rate k₀)
  have us : ContDiff ℝ (⊤ : ℕ∞) u := ps.comp (by fun_prop)
  let g : ℝ → Spins → ℂ := fun q s => if s = (0, 0) then ((f q * u q : ℝ) : ℂ) * Complex.I else 0
  have cg : Continuous fun z : ℝ × Spins => g z.1 z.2 := by
    refine continuous_prod_of_discrete_right.2 fun s => ?_
    have := us.continuous; have := fs.continuous
    by_cases h : s = (0, 0)
    · simp only [g, h, ite_true]; fun_prop
    · simp only [g, h, ite_false]; fun_prop
  -- the bill of the pair
  let E : ℝ × (ℝ × ℝ) → ℝ := fun z => 2 * omega m z.1
  have Es : ContDiff ℝ (⊤ : ℕ∞) E := contDiff_const.mul ((omega_smooth hm).comp contDiff_fst)
  have cE : Continuous fun z : ℝ × Spins => ((2 * omega m z.1 : ℝ) : ℂ) := by have := (omega_smooth hm).continuous; fun_prop
  -- the packet times the coupling
  let G : ℝ × (ℝ × ℝ) → ℂ := fun z => ((x * pull m hi r₀ r₁ z * (f z.1 * u z.1) : ℝ) : ℂ)
  have Gs : ContDiff ℝ (⊤ : ℕ∞) G := Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul ps).mul ((fs.comp contDiff_fst).mul (us.comp contDiff_fst)))
  have G_is : ∀ (q : ℝ) (w : Band c d × Spins), star (pullAt m hi r₀ r₁ x rate q w) * g q w.2 = if w.2 = (0, 0) then G (q, ((w.1 : ℝ), rate w.1)) else 0 := fun q w => by
    by_cases h : w.2 = (0, 0)
    · have i := Complex.I_mul_I
      simp only [pullAt, g, G, h, ite_true, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination (-(x * pull m hi r₀ r₁ (q, ((w.1 : ℝ), rate w.1)) * (f q * u q) : ℂ)) * i
    · simp only [g, h, ite_false, mul_zero]
  let at_ : ℝ → Band c d → ℝ × (ℝ × ℝ) := fun q k => (q, ((k : ℝ), rate k))
  have pick : ∀ {F : ℝ × (ℝ × ℝ) → ℂ}, Continuous F → Continuous fun z : ℝ × Band c d × Spins => if z.2.2 = (0, 0) then F (at_ z.1 z.2.1) else 0 := fun {F} cF => by
    refine by_spin (f := fun q w => if w.2 = (0, 0) then F (at_ q w.1) else 0) fun s => ?_
    by_cases h : s = (0, 0)
    · simp only [h, ite_true]; exact cF.comp (by fun_prop)
    · simp only [h, ite_false]; exact continuous_const
  have slope : ∀ {F : ℝ × (ℝ × ℝ) → ℂ}, ContDiff ℝ (⊤ : ℕ∞) F → ∀ (w : Band c d × Spins) (q : ℝ), HasDerivAt (fun q => if w.2 = (0, 0) then F (at_ q w.1) else 0) (if w.2 = (0, 0) then along F (at_ q w.1) else 0) q := fun {F} sF w q => by
    by_cases h : w.2 = (0, 0)
    · simp only [h, ite_true]; exact along_is sF q _
    · simp only [h, ite_false]; exact hasDerivAt_const q 0
  have i : Continuous fun z : ℝ × Band c d × Spins => (z.1, ((0 : ℝ), (0 : ℝ))) := by fun_prop
  have s : Smooth (fun q (_ : Band c d × Spins) => 2 * omega m q) (fun q _ => along E (q, 0)) (fun q _ => along (along E) (q, 0)) (fun q _ => along (along (along E)) (q, 0))
      (fun q w => star (pullAt m hi r₀ r₁ x rate q w) * g q w.2) (fun q w => if w.2 = (0, 0) then along G (at_ q w.1) else 0) (fun q w => if w.2 = (0, 0) then along (along G) (at_ q w.1) else 0) :=
    { rise := fun p q => along_is Es q 0
      dv := fun p q => along_is (along_smooth Es) q 0
      ddv := fun p q => along_is (along_smooth (along_smooth Es)) q 0
      dG := fun p q => by simp only [G_is]; exact slope Gs p q
      ddG := fun p q => slope (along_smooth Gs) p q
      c0 := (along_smooth Es).continuous.comp i
      c1 := (along_smooth (along_smooth Es)).continuous.comp i
      c2 := (along_smooth (along_smooth (along_smooth Es))).continuous.comp i
      C0 := by simp only [G_is]; exact pick Gs.continuous
      C1 := pick (along_smooth Gs).continuous
      C2 := pick (along_smooth (along_smooth Gs)).continuous }
  have twiceE : ∀ q, along E (q, 0) = 2 * OpenRoom.speed m q := fun q => (along_is Es q 0).unique ((OpenRoom.rate_deriv hm q).const_mul 2)
  obtain ⟨l, l0, t₀, lim⟩ := light_waves_leave (lo := 0) (hi := hi) (evenly c d) (Measure.count : Measure Spins) (ℓ := ⟨fun k => ((2 * rate k : ℝ) : ℂ), by fun_prop⟩) (fun y => Complex.conj_ofReal _)
    (E := fun q _ => 2 * omega m q) (v := fun q _ => along E (q, 0)) (v₁ := fun q _ => along (along E) (q, 0)) (v₂ := fun q _ => along (along (along E)) (q, 0)) s cE cg (pullAt_continuous hm off x cr) (a := b / 3) (b := b) (by positivity) (by linarith) bh
    (fun q hq _ => by rw [twiceE]; exact mul_pos two_pos (OpenRoom.faster hm (by linarith [hq.1]) (by linarith [hq.2])))
    (fun q hq p => by simp only [g, f0 q hq]; simp) (y₀ := ⟨k₀, hk⟩) (by
      simp only [G_is]
      have one : ∀ p : Spins, (∫ q in b / 3..b, if p = (0, 0) then G (q, (k₀, rate k₀)) else 0) = if p = (0, 0) then ((x * ∫ q in b / 3..b, f q * u q ^ 2 : ℝ) : ℂ) else 0 := fun p => by
        by_cases h : p = (0, 0)
        · simp only [h, ite_true]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
          exact intervalIntegral.integral_congr fun q _ => by simp only [G, u]; push_cast; ring
        · simp only [h, ite_false, intervalIntegral.integral_zero]
      simp only [one]
      rw [integral_countable (Integrable.of_finite), tsum_fintype, Finset.sum_eq_single (0, 0) (fun p _ h => by rw [ite_eq_right h, smul_zero]) (by simp)]
      simp only [ite_true, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      have pos : 0 < ∫ q in b / 3..b, f q * u q ^ 2 := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on ((fs.continuous.mul (us.continuous.pow 2)).intervalIntegrable _ _) (fun q hq => ?_) (by linarith)
        have n : u q ≠ 0 := he (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hq.1])]; linarith [hq.2])
        have fp : 0 < f q := f.pos_of_mem_ball (by
          change dist q (2 * b / 3) < b / 3
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
        positivity
      exact_mod_cast mul_ne_zero hx pos.ne')
  exact ⟨cE, g, cg, l, l0, t₀, lim⟩

end E8Transitions.LinkPair
