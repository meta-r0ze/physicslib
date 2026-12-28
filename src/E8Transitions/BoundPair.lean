import E8Transitions.StaysTogether
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The bound pair

`StaysTogether`: a pair with a mean bill below two free records does not part. This module asks for the state itself.

**The pair.** The state is an amplitude on the places of one record as seen from the other. `H₀` is the bill of two that are free, with the least value `least`, which is two rest phases. `w x` is what the two save at the place `x` (`StaysTogether.saves`, or the field of two opposite charges), and it goes to zero far away.

* `fades_compact`: what fades far away can act on the pair only in as good as finitely many ways.
* `lowest_is_there`: **so if any state has a mean bill below two free ones, there is a lowest state.** It is a state and no limit of states, and it has one bill, below `least`.
* `only_turns`: **the pulse only turns its phase.** So it is a held record: it stays as it is at each time, and the two never part.
* `wide_pair`: a pair whose saving falls off as one over the distance has such a state, **however small the saving is**, if a state of the width `L` costs `A/L²` at most to hold. For the matter of `RootHop` it does (`WidePair.matter_bound`).
* `how_near`: it is not spread without end. Its mean saving is at least what is missing to two free ones.

**How large it is**, by hand for a small saving: matter of `RootHop` has the bill `m + (16/m + 4) k²` at long waves. For a saving `s/r` the pair is then `(64/m + 16)/s` hops wide, and `s²/(128/m + 32)` below two free records. `tools/bound_pair.py` finds the lowest state with the whole rate in three directions, and it is there.

**Does it turn into light?** Its bill is near `2 m`, and this is in the band of two waves of light. So if light can take the pair up, a part of it goes off for good (`OutForGood.into_light`), and by number all of it does (`tools/pair_leaves.py`). Light takes up only a record and its empty place, since the charge is kept (`E8Action.OnePulse`, `PairBirth.neutral`). **So a pair of opposite records made by light decays, and a pair that can not end as light lasts.**

**Limits.** `H₀` is any bill with a least value. That a wide state costs `A/L²` is a premise here, and `WidePair` derives it for matter. The saving is a number for each place, given from outside. The two together are at rest.
-/

noncomputable section
namespace E8Transitions.BoundPair
open Filter Topology OutForGood StaysTogether

section Lowest
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem bill_real {H : K →L[ℂ] K} (h : IsSelfAdjoint H) (v : K) : ((bill H v).re : ℂ) = bill H v := by
  have s := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h) v v
  change inner ℂ (H v) v = inner ℂ v (H v) at s
  refine Complex.conj_eq_iff_re.1 ?_
  rw [bill, inner_conj_symm, s]

omit [CompleteSpace K] in
theorem self_in (v : K) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [this]; push_cast; rfl

/-- For a bill that is never below zero, a small mean bill is a small effect. -/
theorem small_effect {A : K →L[ℂ] K} (h : IsSelfAdjoint A) (pos : ∀ v, 0 ≤ (bill A v).re) (v : K) : ‖A v‖ ^ 2 ≤ ‖A‖ * (bill A v).re := by
  by_cases z : ‖A‖ = 0
  · rw [norm_eq_zero.1 z]; simp
  have a0 : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
  have sym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h) v (A v)
  change inner ℂ (A v) (A v) = inner ℂ v (A (A v)) at sym
  have p := pos (v - ((‖A‖⁻¹ : ℝ) : ℂ) • A v)
  have e : bill A (v - ((‖A‖⁻¹ : ℝ) : ℂ) • A v) = bill A v - ((2 * ‖A‖⁻¹ * ‖A v‖ ^ 2 : ℝ) : ℂ) + ((‖A‖⁻¹ ^ 2 : ℝ) : ℂ) * bill A (A v) := by
    simp only [bill, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← sym, self_in]; push_cast; ring
  have q : (bill A (A v)).re ≤ ‖A‖ * ‖A v‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (A v) (A (A v))).trans ?_)
    calc ‖A v‖ * ‖A (A v)‖ ≤ ‖A v‖ * (‖A‖ * ‖A v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  rw [e, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at p
  have r : ‖A‖⁻¹ ^ 2 * (bill A (A v)).re ≤ ‖A‖⁻¹ * ‖A v‖ ^ 2 := by
    calc _ ≤ ‖A‖⁻¹ ^ 2 * (‖A‖ * ‖A v‖ ^ 2) := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := by field_simp
  have t : ‖A‖⁻¹ * ‖A v‖ ^ 2 ≤ (bill A v).re := by linarith
  rwa [inv_mul_le_iff₀ a0] at t

/-- **There is a lowest state.** -/
theorem lowest_is_there {H₀ V : K →L[ℂ] K} (h₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (few : IsCompactOperator V) {least : ℝ} (free : ∀ v, least * ‖v‖ ^ 2 ≤ (bill H₀ v).re)
    {φ₀ : K} (low : (bill (H₀ - V) φ₀).re < least * ‖φ₀‖ ^ 2) :
    ∃ φ : K, ∃ level : ℝ, ‖φ‖ = 1 ∧ level < least ∧ (H₀ - V) φ = (level : ℂ) • φ ∧ ∀ v, level * ‖v‖ ^ 2 ≤ (bill (H₀ - V) v).re := by
  set H := H₀ - V with hH
  have h : IsSelfAdjoint H := h₀.sub hV
  have scale : ∀ (c : ℂ) (v : K), (bill H (c • v)).re = ‖c‖ ^ 2 * (bill H v).re := fun c v => by
    have : bill H (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) * bill H v := by
      simp only [bill, map_smul, inner_smul_left, inner_smul_right]
      rw [← mul_assoc, Complex.mul_conj']; push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  have n0 : φ₀ ≠ 0 := by rintro rfl; simp [bill] at low
  -- the lowest mean bill
  let S : Set ℝ := {b | ∃ v : K, ‖v‖ = 1 ∧ b = (bill H v).re}
  have below : ∀ b ∈ S, -‖H‖ ≤ b := by
    rintro b ⟨v, hv, rfl⟩
    have := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) v (H v)).trans (mul_le_mul_of_nonneg_left (H.le_opNorm v) (norm_nonneg v)))
    rw [hv, mul_one, one_mul] at this
    exact (abs_le.1 this).1
  have bdd : BddBelow S := ⟨_, below⟩
  let u : K := ((‖φ₀‖⁻¹ : ℝ) : ℂ) • φ₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, n0]
  have uS : (bill H u).re ∈ S := ⟨u, hu, rfl⟩
  have ulow : (bill H u).re < least := by
    have p : 0 < ‖φ₀‖ := norm_pos_iff.2 n0
    simp only [u]
    rw [scale, Complex.norm_real, norm_inv, norm_norm, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    linarith
  let level := sInf S
  have lev : level < least := (csInf_le bdd uS).trans_lt ulow
  have all : ∀ v, level * ‖v‖ ^ 2 ≤ (bill H v).re := fun v => by
    by_cases hv : v = 0
    · simp [hv, bill]
    have p : 0 < ‖v‖ := norm_pos_iff.2 hv
    have : level ≤ (bill H (((‖v‖⁻¹ : ℝ) : ℂ) • v)).re := csInf_le bdd ⟨_, by simp [norm_smul, hv], rfl⟩
    rw [scale, Complex.norm_real, norm_inv, norm_norm, inv_pow, le_inv_mul_iff₀ (by positivity)] at this
    linarith
  -- states that come near it
  obtain ⟨b, -, hb, bS⟩ := exists_seq_tendsto_sInf ⟨_, uS⟩ bdd
  choose f fn fb using bS
  let A := H - (level : ℂ) • (1 : K →L[ℂ] K)
  have hA : IsSelfAdjoint A := h.sub (by
    rw [IsSelfAdjoint, star_smul, star_one]; congr 1; exact Complex.conj_ofReal _)
  have billA : ∀ v, (bill A v).re = (bill H v).re - level * ‖v‖ ^ 2 := fun v => by
    simp only [A, bill, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, self_in, Complex.sub_re]
    congr 1; rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have eff : Tendsto (fun n => A (f n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have sq : Tendsto (fun n => ‖A (f n)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => small_effect hA (fun v => by rw [billA]; linarith [all v]) (f n)) ?_
      have : Tendsto (fun n => ‖A‖ * (b n - level)) atTop (𝓝 (‖A‖ * (level - level))) := (hb.sub_const _).const_mul _
      rw [sub_self, mul_zero] at this
      refine this.congr fun n => ?_
      rw [billA, fn, ← fb]; ring
    simpa using sq.sqrt
  -- the saving brings a part of them to a limit
  obtain ⟨y, -, σ, hσ, hy⟩ := (few.isCompact_closure_image_closedBall 1).tendsto_subseq (x := fun n => V (f n)) fun n => subset_closure ⟨f n, by simp [fn], rfl⟩
  let B := H₀ - (level : ℂ) • (1 : K →L[ℂ] K)
  have Bf : ∀ v, B v = A v + V v := fun v => by simp only [A, B, hH, sub_apply]; abel
  have grow : ∀ v, (least - level) * ‖v‖ ≤ ‖B v‖ := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    have p : 0 < ‖v‖ := norm_pos_iff.2 hv
    have a : (least - level) * ‖v‖ ^ 2 ≤ (bill B v).re := by
      have : (bill B v).re = (bill H₀ v).re - level * ‖v‖ ^ 2 := by
        simp only [B, bill, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, self_in, Complex.sub_re]
        congr 1; rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [this]; linarith [free v]
    have c := a.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (B v)))
    refine le_of_mul_le_mul_left ?_ p
    linarith
  have lim : Tendsto (fun n => B (f (σ n))) atTop (𝓝 y) := by
    have := (eff.comp hσ.tendsto_atTop).add hy
    rw [zero_add] at this
    exact this.congr fun n => (Bf _).symm
  have d := sub_pos.2 lev
  have cau : CauchySeq fun n => f (σ n) := by
    refine Metric.cauchySeq_iff'.2 fun ε he => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε * (least - level)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have a := hN n hn
    rw [dist_eq_norm, ← map_sub] at a
    rw [dist_eq_norm]
    have := (grow _).trans_lt a
    nlinarith
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete cau
  have one : ‖φ‖ = 1 := tendsto_nhds_unique hφ.norm (by simp [fn])
  have zero : A φ = 0 := tendsto_nhds_unique ((A.continuous.tendsto φ).comp hφ) (eff.comp hσ.tendsto_atTop)
  refine ⟨φ, level, one, lev, ?_, all⟩
  have : H φ - (level : ℂ) • φ = 0 := zero
  exact sub_eq_zero.1 this

/-- **The pulse only turns its phase.** -/
theorem only_turns {H : K →L[ℂ] K} {φ : K} {level : ℝ} (at_ : H φ = (level : ℂ) • φ) (t : ℝ) : turn H t φ = Complex.exp (-(t * level) * Complex.I) • φ := by
  have flat := is_const_of_deriv_eq_zero (f := fun t : ℝ => Complex.exp ((t * level) * Complex.I) • turn H t φ) (fun t => ?_) (fun t => ?_) t 0
  · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, turn_zero, one_apply_eq_self] at flat
    calc turn H t φ = Complex.exp (-(t * level) * Complex.I) • (Complex.exp ((t * level) * Complex.I) • turn H t φ) := by
          rw [smul_smul, ← Complex.exp_add]; simp
      _ = _ := by rw [flat]
  all_goals
    have c : H * turn H t = turn H t * H := by
      have a := (turn_deriv H t).unique (turn_deriv' H t)
      rw [mul_smul_comm, smul_mul_assoc] at a
      exact (smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) a).symm
    have e : H (turn H t φ) = (level : ℂ) • turn H t φ := by
      have := congrArg (fun A : K →L[ℂ] K => A φ) c
      rw [mul_apply_eq_comp, mul_apply_eq_comp, at_, map_smul] at this; exact this
    have p : HasDerivAt (fun t : ℝ => Complex.exp ((t * level) * Complex.I)) (Complex.exp ((t * level) * Complex.I) * (level * Complex.I)) t := by
      have := (((hasDerivAt_id' t).ofReal_comp.mul_const (level : ℂ)).mul_const Complex.I).cexp
      simpa using this
    have d := p.smul (path_deriv H φ t)
  · exact d.differentiableAt
  · refine d.deriv.trans ?_
    rw [e, smul_smul, smul_smul, ← add_smul]
    convert zero_smul ℂ _ using 2; ring

omit [CompleteSpace K] in
/-- **It is not spread without end**: its mean saving is at least what is missing. -/
theorem how_near {H₀ V : K →L[ℂ] K} {least level : ℝ} (free : ∀ v, least * ‖v‖ ^ 2 ≤ (bill H₀ v).re) {φ : K} (one : ‖φ‖ = 1) (at_ : (H₀ - V) φ = (level : ℂ) • φ) : least - level ≤ (bill V φ).re := by
  have f := free φ
  have e : bill H₀ φ = (level : ℂ) * ((‖φ‖ ^ 2 : ℝ) : ℂ) + bill V φ := by
    have : H₀ φ = (level : ℂ) • φ + V φ := by rw [← at_, sub_apply]; abel
    rw [bill, this, inner_add_right, inner_smul_right, self_in]; rfl
  rw [e, one] at f
  simp at f; linarith
end Lowest

/-! ## The saving at each place -/

section Places
variable {ι : Type*}

abbrev State (ι : Type*) := lp (fun _ : ι => ℂ) 2

theorem fits {w : ι → ℝ} {B : ℝ} (top : ∀ i, |w i| ≤ B) (x : State ι) : Memℓp (fun i => (w i : ℂ) * x i) 2 := by
  have s := (lp.memℓp x).summable (by norm_num)
  refine memℓp_gen (.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (s.mul_left (B ^ (2 : ENNReal).toReal)))
  rw [norm_mul, Complex.norm_real, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (top i) (by norm_num)) (by positivity)

/-- What is saved at each place. -/
def saving (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) : State ι →L[ℂ] State ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨_, fits top x⟩
      map_add' := fun x y => by ext i; exact mul_add _ _ _
      map_smul' := fun c x => by ext i; simp; ring } B fun x => by
    have B0 : 0 ≤ B ∨ IsEmpty ι := by
      by_cases h : Nonempty ι
      · obtain ⟨i⟩ := h; exact .inl ((abs_nonneg _).trans (top i))
      · exact .inr (not_nonempty_iff.1 h)
    rcases B0 with B0 | e
    · refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      rw [Real.mul_rpow B0 (norm_nonneg _), lp.norm_rpow_eq_tsum (by norm_num) x, ← tsum_mul_left]
      have s := ((lp.memℓp x).summable (by norm_num)).mul_left (B ^ (2 : ENNReal).toReal)
      have le : ∀ i, ‖(w i : ℂ) * x i‖ ^ (2 : ENNReal).toReal ≤ B ^ (2 : ENNReal).toReal * ‖x i‖ ^ (2 : ENNReal).toReal := fun i => by
        rw [norm_mul, Complex.norm_real, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (top i) (by norm_num)) (by positivity)
      exact Summable.tsum_le_tsum le (.of_nonneg_of_le (fun i => by positivity) le s) s
    · have : x = 0 := by ext i; exact e.elim i
      subst this; rw [norm_zero, mul_zero]; refine le_of_eq (norm_eq_zero.2 ?_); ext i; exact e.elim i

theorem saving_apply (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) (x : State ι) (i : ι) : saving w top x i = (w i : ℂ) * x i := rfl

theorem saving_bill (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) (x y : State ι) : inner ℂ x (saving w top y) = ∑' i, (w i : ℂ) * (y i * (starRingEnd ℂ) (x i)) := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by rw [saving_apply, RCLike.inner_apply]; ring

theorem saving_adjoint (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) : IsSelfAdjoint (saving w top) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (saving w top x) y = inner ℂ x (saving w top y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => by simp only [saving_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- **What fades far away acts in as good as finitely many ways.** -/
theorem fades_compact [DecidableEq ι] (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) (fades : Tendsto w cofinite (𝓝 0)) : IsCompactOperator (saving w top) := by
  let part : Finset ι → State ι →L[ℂ] State ι := fun S => ∑ i ∈ S, (w i : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i ∘L lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i)
  have part_at : ∀ S x i, part S x i = if i ∈ S then (w i : ℂ) * x i else 0 := fun S x i => by
    simp only [part, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : i ∈ S
    · rw [Finset.sum_eq_single_of_mem i h fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)]]
      simp [h, lp.evalCLM]
    · rw [Finset.sum_eq_zero fun j hj => by simp [Pi.single_eq_of_ne (show i ≠ j from fun e => h (e ▸ hj))]]
      simp [h]
  refine isCompactOperator_of_tendsto (F := part) (l := atTop) (Metric.tendsto_atTop.2 fun ε he => ?_) (.of_forall fun S => ?_)
  · have fin : {i | ¬|w i| < ε / 2}.Finite := by
      have := (Metric.tendsto_nhds.1 fades) (ε / 2) (by positivity)
      simpa [Filter.eventually_cofinite] using this
    refine ⟨fin.toFinset, fun S hS => ?_⟩
    have off : ∀ i, |if i ∈ S then 0 else w i| ≤ ε / 2 := fun i => by
      by_cases h : i ∈ S
      · simp only [h, ite_true, abs_zero]; positivity
      · simp only [h, ite_false]
        by_contra k
        exact h (hS (fin.mem_toFinset.2 fun j => k j.le))
    have e : part S - saving w top = -saving (fun i => if i ∈ S then 0 else w i) off := by
      ext x i
      change part S x i - saving w top x i = -(saving _ off x i)
      rw [part_at, saving_apply, saving_apply]
      by_cases h : i ∈ S <;> simp [h]
    rw [dist_eq_norm, e, norm_neg]
    exact (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans_lt (by linarith)
  · have one : ∀ i, IsCompactOperator ((w i : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i ∘L lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i) : State ι →L[ℂ] State ι) := fun i =>
      IsCompactOperator.smul ((isCompactOperator_of_locallyCompactSpace_dom (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i)).clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i)) (w i : ℂ)
    exact (compactOperator (RingHom.id ℂ) (State ι) (State ι)).sum_mem fun i _ => one i

/-- **A wide pair is bound**, however small the saving. -/
theorem wide_pair [DecidableEq ι] {H₀ : State ι →L[ℂ] State ι} (h₀ : IsSelfAdjoint H₀) {least : ℝ} (free : ∀ v, least * ‖v‖ ^ 2 ≤ (bill H₀ v).re)
    (w : ι → ℝ) {B : ℝ} (top : ∀ i, |w i| ≤ B) (fades : Tendsto w cofinite (𝓝 0)) {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (wide : ∀ L : ℝ, 1 ≤ L → ∃ φ : State ι, ‖φ‖ = 1 ∧ (bill H₀ φ).re ≤ least + A / L ^ 2 ∧ s / L ≤ (bill (saving w top) φ).re) :
    ∃ φ : State ι, ∃ level : ℝ, ‖φ‖ = 1 ∧ level < least ∧ (∀ t, turn (H₀ - saving w top) t φ = Complex.exp (-(t * level) * Complex.I) • φ) ∧ least - level ≤ (bill (saving w top) φ).re := by
  obtain ⟨L₀, _, wins⟩ := spread_wins hA hs
  obtain ⟨φ₀, n, cost, gain⟩ := wide (max 1 (L₀ + 1)) (le_max_left _ _)
  have win := wins (max 1 (L₀ + 1)) (by have := le_max_right 1 (L₀ + 1); linarith)
  obtain ⟨φ, level, one, lev, at_, -⟩ := lowest_is_there h₀ (saving_adjoint w top) (fades_compact w top fades) free (φ₀ := φ₀) (by
    have : bill (H₀ - saving w top) φ₀ = bill H₀ φ₀ - bill (saving w top) φ₀ := by simp [bill, inner_sub_right]
    rw [this, Complex.sub_re, n]; linarith)
  exact ⟨φ, level, one, lev, only_turns at_, how_near free one at_⟩
end Places

end E8Transitions.BoundPair
