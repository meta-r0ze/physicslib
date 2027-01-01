import E8Transitions.BoundPair
import E8Transitions.InSpace

/-!
# Is there a held state when a way out is there?

The world is that of `OutForGood`: one state with the bill `ε`, and products with any momentum, each with its own bill `E`. The state goes over to the products with the amplitude `h`, and back. A state is held if the pulse only turns its phase, so if it has one rate for the whole total.

* **A closed way**: if the state costs less than the least of the products, **there is a held state** (`closed_held`), for each strength of the coupling. It is the state with a little of the products around it, and its rate is not above `ε`. So the overlap with it never fades (`never_fades`).
* **An open way**: **no state is held at a rate that the products can have** (`open_none`), if the coupling is not zero at one point with this rate. The part among the products would have to be `h/(E − z)`, and its square has no finite sum.
* `below_none`: and below the products there is none either, if the state costs more than their least by enough. What is enough is one sum over the products, and it goes as the square of the coupling.

**What it says.** It is not the coupling that decides if a record can last, but the room: is there a product with its bill?

**Limits.** That no state is held does not say how fast the state goes. `HowFast` has this, and that all of it goes, for a weak coupling. `InSpace.leaves_in_space` has that a part leaves for good at each coupling.
-/

noncomputable section
namespace E8Transitions.OpenOrClosed
open Filter Topology MeasureTheory OutForGood InSpace

section general
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The bills of the products, as numbers of the phase. -/
def bills (e : C(X, ℝ)) : C(X, ℂ) := ⟨fun y => (e y : ℂ), by fun_prop⟩

/-- The total: the bills of the state and of the products, and the way between them. -/
def total (μ : Measure X) [IsFiniteMeasure μ] (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) : World μ →L[ℂ] World μ :=
  alone μ ε (bills e) + meet (packet h)

theorem sum_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A B : K →L[ℂ] K} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) : IsSelfAdjoint (A + B) := ha.add hb

theorem total_self (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) : IsSelfAdjoint (total μ ε e h) :=
  sum_self (alone_adjoint ε (bills e) fun y => by simp [bills]) (meet_adjoint (packet h))

/-- What a rate for the whole asks of the two parts. -/
theorem parts {ε : ℝ} {e : C(X, ℝ)} {h : C(X, ℂ)} {z : ℝ} {x : World μ} (turns : total μ ε e h x = (z : ℂ) • x) :
    (ε : ℂ) * x.fst + inner ℂ (packet h : Pair μ) x.snd = z * x.fst ∧ ∀ᵐ y ∂μ, ((e y - z : ℝ) : ℂ) * x.snd y = -(x.fst * h y) := by
  have a : (ε : ℂ) * x.fst + inner ℂ (packet h : Pair μ) x.snd = z * x.fst := congrArg (fun w : World μ => w.fst) turns
  have b : each μ (bills e) x.snd + x.fst • (packet h : Pair μ) = (z : ℂ) • x.snd := congrArg (fun w : World μ => w.snd) turns
  refine ⟨a, ?_⟩
  filter_upwards [each_apply (bills e) x.snd, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ h, Lp.coeFn_add (each μ (bills e) x.snd) (x.fst • (packet h : Pair μ)),
    Lp.coeFn_smul x.fst (packet h : Pair μ), Lp.coeFn_smul (z : ℂ) x.snd] with y h1 h2 h3 h4 h5
  have k := congrArg (fun f : Pair μ => f y) b
  rw [h3, h5, Pi.add_apply, h1, h4, Pi.smul_apply, Pi.smul_apply, packet, h2] at k
  simp only [bills, ContinuousMap.coe_mk, smul_eq_mul] at k
  push_cast
  linear_combination k

/-- **What is held only turns its phase.** -/
theorem only_phase {ε : ℝ} {e : C(X, ℝ)} {h : C(X, ℂ)} {z : ℝ} {x : World μ} (turns : total μ ε e h x = (z : ℂ) • x) (t : ℝ) : turn (total μ ε e h) t x = Complex.exp (-(t * z) * Complex.I) • x := BoundPair.only_turns turns t

/-! ## Closed -/

/-- **A closed state is held.** It costs less than each product. Then there is a state with one rate for the whole, not above `ε`, and the first state has the part `1` in it. -/
theorem closed_held {ε e₀ : ℝ} {e : C(X, ℝ)} (h : C(X, ℂ)) (least : ∀ y, e₀ ≤ e y) (closed : ε < e₀) : ∃ z ≤ ε, ∃ x : World μ, x.fst = 1 ∧ total μ ε e h x = (z : ℂ) • x := by
  have D : 0 < e₀ - ε := sub_pos.2 closed
  let N : ℝ → X → ℝ := fun z y => ‖h y‖ ^ 2 / max (e y - z) (e₀ - ε)
  have dp : ∀ z y, 0 < max (e y - z) (e₀ - ε) := fun z y => D.trans_le (le_max_right _ _)
  have N0 : ∀ z y, 0 ≤ N z y := fun z y => div_nonneg (sq_nonneg _) (dp z y).le
  have Nle : ∀ z y, N z y ≤ ‖h y‖ ^ 2 / (e₀ - ε) := fun z y => div_le_div_of_nonneg_left (sq_nonneg _) D (le_max_right _ _)
  have cN : ∀ z, Continuous (N z) := fun z => Continuous.div (by fun_prop) (by fun_prop) fun y => (dp z y).ne'
  have fin : ∀ f : X → ℝ, Continuous f → Integrable f μ := fun f cf => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    exact Integrable.of_bound cf.aestronglyMeasurable M (.of_forall fun y => hM y trivial)
  have cI : Continuous fun z => ∫ y, N z y ∂μ := by
    refine continuous_of_dominated (bound := fun y => ‖h y‖ ^ 2 / (e₀ - ε)) (fun z => (cN z).aestronglyMeasurable) (fun z => .of_forall fun y => ?_) (fin _ (by fun_prop)) (.of_forall fun y => Continuous.div (by fun_prop) (by fun_prop) fun z => (dp z y).ne')
    rw [Real.norm_of_nonneg (N0 z y)]; exact Nle z y
  set B : ℝ := ∫ y, ‖h y‖ ^ 2 / (e₀ - ε) ∂μ with hB
  have B0 : 0 ≤ B := integral_nonneg fun y => by positivity
  have le : ε - B ≤ ε := by linarith
  obtain ⟨z, hz, root⟩ : (0 : ℝ) ∈ (fun z => ε - z - ∫ y, N z y ∂μ) '' Set.Icc (ε - B) ε := by
    refine intermediate_value_Icc' le (Continuous.continuousOn (by fun_prop)) ⟨?_, ?_⟩
    · have := integral_nonneg (μ := μ) (f := N ε) (N0 ε); change ε - ε - ∫ y, N ε y ∂μ ≤ 0; linarith
    · have := integral_mono (μ := μ) (fin _ (cN (ε - B))) (fin _ (by fun_prop)) (Nle (ε - B)); change 0 ≤ ε - (ε - B) - ∫ y, N (ε - B) y ∂μ; linarith
  have big : ∀ y, e₀ - ε ≤ e y - z := fun y => by linarith [least y, hz.2]
  have pos : ∀ y, 0 < e y - z := fun y => D.trans_le (big y)
  let ξ : C(X, ℂ) := ⟨fun y => -(h y / ((e y - z : ℝ) : ℂ)), (Continuous.div (by fun_prop) (by fun_prop) fun y => by exact_mod_cast (pos y).ne').neg⟩
  have sum : inner ℂ (packet h : Pair μ) (packet ξ) = ((-(ε - z) : ℝ) : ℂ) := by
    have i : ∫ y, N z y ∂μ = ε - z := by change ε - z - ∫ y, N z y ∂μ = 0 at root; linarith
    rw [← i, L2.inner_def, ← integral_neg, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ h, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ ξ] with y h1 h2
    rw [packet, packet, h1, h2]
    simp only [N, max_eq_left (big y), ξ, ContinuousMap.coe_mk, RCLike.inner_apply]
    have := Complex.mul_conj (h y)
    rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this ⊢
    rw [← this]; ring
  refine ⟨z, hz.2, WithLp.toLp 2 (1, packet ξ), rfl, ?_⟩
  have b : each μ (bills e) (packet ξ) + (packet h : Pair μ) = (z : ℂ) • packet ξ := by
    have m : each μ (bills e) (packet ξ) = packet ((bills e) * ξ) := by
      refine Lp.ext ?_
      filter_upwards [each_apply (bills e) (packet ξ : Pair μ), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ ξ, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ ((bills e) * ξ)] with y h1 h2 h3
      rw [h1, packet, h2, packet, h3]; rfl
    rw [m, packet, packet, packet, ← map_add, ← map_smul]
    congr 1
    ext y
    have := (pos y).ne'
    have n : ((e y : ℂ) - z) ≠ 0 := by exact_mod_cast this
    simp only [bills, ξ, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    push_cast
    field_simp; ring
  change WithLp.toLp 2 ((ε : ℂ) * 1, each μ (bills e) (packet ξ)) + WithLp.toLp 2 (inner ℂ (packet h : Pair μ) (packet ξ), (1 : ℂ) • (packet h : Pair μ)) = (z : ℂ) • WithLp.toLp 2 ((1 : ℂ), (packet ξ : Pair μ))
  rw [sum, one_smul, ← WithLp.toLp_add, ← WithLp.toLp_smul, Prod.mk_add_mk, Prod.smul_mk, b]
  congr 2
  push_cast; simp only [smul_eq_mul]; ring

/-- **What is held never fades.** The first state keeps its overlap with it for all time. -/
theorem never_fades {ε : ℝ} {e : C(X, ℝ)} {h : C(X, ℂ)} {z : ℝ} {x : World μ} (turns : total μ ε e h x = (z : ℂ) • x) (one : x.fst = 1) (t : ℝ) : ‖inner ℂ (turn (total μ ε e h) t x) (turn (total μ ε e h) t (light : World μ))‖ = 1 ∧
    ‖inner ℂ x (turn (total μ ε e h) t (light : World μ))‖ = 1 := by
  have u : ‖inner ℂ (turn (total μ ε e h) t x) (turn (total μ ε e h) t (light : World μ))‖ = 1 := by
    rw [ContinuousLinearMap.inner_map_map_of_mem_unitary (turn_unitary (total_self ε e h) t), ← inner_conj_symm, light_sees, one]; simp
  refine ⟨u, ?_⟩
  rw [only_phase turns t, inner_smul_left, norm_mul] at u
  have p : ‖(starRingEnd ℂ) (Complex.exp (-(t * z) * Complex.I))‖ = 1 := by
    rw [RCLike.norm_conj, show -((t : ℂ) * z) * Complex.I = ((-(t * z) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rwa [p, one_mul] at u

/-! ## Open, below the products -/

/-- **Below the products nothing is held**, if the state costs more than their least `e₀` by more than one sum over them. -/
theorem below_none {ε e₀ : ℝ} {e : C(X, ℝ)} {h : C(X, ℂ)} (least : ∀ᵐ y ∂μ, e₀ < e y) (sums : Integrable (fun y => ‖h y‖ ^ 2 / (e y - e₀)) μ) (enough : ∫ y, ‖h y‖ ^ 2 / (e y - e₀) ∂μ < ε - e₀)
    {z : ℝ} (hz : z ≤ e₀) {x : World μ} (turns : total μ ε e h x = (z : ℂ) • x) : x = 0 := by
  obtain ⟨a, b⟩ := parts turns
  have ξ : x.snd =ᵐ[μ] fun y => -(x.fst * (h y / ((e y - z : ℝ) : ℂ))) := by
    filter_upwards [b, least] with y h1 h2
    have n : ((e y - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 (hz.trans_lt h2)).ne'
    field_simp; linear_combination h1
  have s : inner ℂ (packet h : Pair μ) x.snd = -(x.fst * ((∫ y, ‖h y‖ ^ 2 / (e y - z) ∂μ : ℝ) : ℂ)) := by
    rw [L2.inner_def, ← integral_complex_ofReal, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ξ, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ h] with y h1 h2
    rw [h1, packet, h2, RCLike.inner_apply]
    have := Complex.mul_conj (h y)
    rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this ⊢
    rw [← this]; ring
  have x0 : x.fst = 0 := by
    by_contra n
    rw [s] at a
    have k : ((ε - z : ℝ) : ℂ) = ((∫ y, ‖h y‖ ^ 2 / (e y - z) ∂μ : ℝ) : ℂ) := mul_left_cancel₀ n (by push_cast; linear_combination a)
    have k' : ε - z = ∫ y, ‖h y‖ ^ 2 / (e y - z) ∂μ := by exact_mod_cast k
    have : ∫ y, ‖h y‖ ^ 2 / (e y - z) ∂μ ≤ ∫ y, ‖h y‖ ^ 2 / (e y - e₀) ∂μ := by
      refine integral_mono_of_nonneg ?_ sums ?_
      · filter_upwards [least] with y h2; exact div_nonneg (sq_nonneg _) (sub_nonneg.2 (hz.trans h2.le))
      · filter_upwards [least] with y h2; exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.2 h2) (by linarith)
    linarith
  have s0 : x.snd = 0 := by
    refine Lp.ext ?_
    filter_upwards [ξ, Lp.coeFn_zero ℂ 2 μ] with y h1 h2
    rw [h1, h2, x0]; simp
  calc x = WithLp.toLp 2 (x.fst, x.snd) := rfl
    _ = 0 := by rw [x0, s0]; rfl
end general

/-! ## Open, at a rate of the products -/

section band
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] (ν : Measure P) [IsFiniteMeasure ν] {lo hi : ℝ}

omit [CompactSpace P] in
/-- Few products have just this bill, if it rises with `q`. -/
theorem few {e : C(Band lo hi × P, ℝ)} (up : ∀ p, StrictMono fun q => e (q, p)) (z : ℝ) : ∀ᵐ y ∂(All lo hi ν), e y ≠ z := by
  have m : MeasurableSet {y | e y = z} := (isClosed_eq e.continuous continuous_const).measurableSet
  rw [ae_iff]
  simp only [not_not]
  rw [All, Measure.prod_apply_symm m]
  refine (lintegral_congr fun p => ?_).trans lintegral_zero
  have one : ((fun q => (q, p)) ⁻¹' {y : Band lo hi × P | e y = z}).Subsingleton := fun q hq q' hq' => (up p).injective (Eq.trans hq (Eq.symm hq'))
  rw [evenly, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  exact (one.image _).measure_zero _

/-- **At a rate of the products nothing is held.** The bill rises with `q`, at most by `L`. At one point inside the band it is `z`, and there the coupling is not zero. -/
theorem open_none [ν.IsOpenPosMeasure] {ε : ℝ} {e : C(Band lo hi × P, ℝ)} {h : C(Band lo hi × P, ℂ)} (up : ∀ p, StrictMono fun q => e (q, p)) {L : ℝ} (hL : 0 < L) (lip : ∀ p q q', |e (q, p) - e (q', p)| ≤ L * |(q : ℝ) - q'|)
    {z : ℝ} {q₀ : Band lo hi} {p₀ : P} (hlo : lo < q₀) (hhi : (q₀ : ℝ) < hi) (there : e (q₀, p₀) = z) (sees : h (q₀, p₀) ≠ 0) {x : World (All lo hi ν)} (turns : total (All lo hi ν) ε e h x = (z : ℂ) • x) : x = 0 := by
  obtain ⟨-, b⟩ := parts turns
  have ξ : x.snd =ᵐ[All lo hi ν] fun y => -(x.fst * (h y / ((e y - z : ℝ) : ℂ))) := by
    filter_upwards [b, few ν up z] with y h1 h2
    have n : ((e y - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h2
    field_simp; linear_combination h1
  have x0 : x.fst = 0 := by
    by_contra n
    have int : Integrable (fun y => -(x.fst * (h y / ((e y - z : ℝ) : ℂ)))) (All lo hi ν) := ((Lp.memLp x.snd).integrable one_le_two).congr ξ
    have sec := int.prod_left_ae
    -- near the point the coupling is not small
    have c0 : 0 < ‖h (q₀, p₀)‖ / 2 := by have := norm_pos_iff.2 sees; positivity
    have near : ∀ᶠ y in 𝓝 (q₀, p₀), ‖h (q₀, p₀)‖ / 2 < ‖h y‖ := (h.continuous.norm.tendsto _).eventually (lt_mem_nhds (by linarith))
    rw [nhds_prod_eq] at near
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 near
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 hA
    obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d, 0 < d ∧ d < r ∧ d < q₀ - lo ∧ d < hi - q₀ := ⟨min r (min (q₀ - lo) (hi - q₀)) / 2, by have := sub_pos.2 hlo; have := sub_pos.2 hhi; positivity,
      by have := min_le_left r (min ((q₀ : ℝ) - lo) (hi - q₀)); linarith, by have := (min_le_right r (min ((q₀ : ℝ) - lo) (hi - q₀))).trans (min_le_left _ _); have := sub_pos.2 hlo; linarith,
      by have := (min_le_right r (min ((q₀ : ℝ) - lo) (hi - q₀))).trans (min_le_right _ _); have := sub_pos.2 hhi; linarith⟩
    let l : Band lo hi := ⟨q₀ - d, by constructor <;> linarith⟩
    let u : Band lo hi := ⟨q₀ + d, by constructor <;> linarith⟩
    have el : ∀ᶠ p in 𝓝 p₀, e (l, p) < z := ((e.continuous.comp (by fun_prop : Continuous fun p => (l, p))).tendsto p₀).eventually (gt_mem_nhds (by rw [← there]; exact up p₀ (Subtype.mk_lt_mk.2 (by linarith))))
    have eu : ∀ᶠ p in 𝓝 p₀, z < e (u, p) := ((e.continuous.comp (by fun_prop : Continuous fun p => (u, p))).tendsto p₀).eventually (lt_mem_nhds (by rw [← there]; exact up p₀ (Subtype.mk_lt_mk.2 (by linarith))))
    -- some `p` near by has a sum along `q`
    obtain ⟨p, ⟨⟨pB, pl⟩, pu⟩, ip⟩ : ∃ p, ((B p ∧ e (l, p) < z) ∧ z < e (u, p)) ∧ Integrable (fun q => -(x.fst * (h (q, p) / ((e (q, p) - z : ℝ) : ℂ)))) (evenly lo hi) := by
      obtain ⟨V, hV, oV, mV⟩ := eventually_nhds_iff.1 ((hB.and el).and eu)
      by_contra none
      push Not at none
      have : ν V = 0 := measure_mono_null (fun p hp => none p (hV p hp)) (ae_iff.1 sec)
      exact (oV.measure_pos ν ⟨p₀, mV⟩).ne' this
    -- its bill is `z` at one `s`
    have ce : Continuous fun q : Band lo hi => e (q, p) := e.continuous.comp (by fun_prop)
    obtain ⟨s, hs, es⟩ : ∃ s : Band lo hi, s ∈ Set.Ioo l u ∧ e (s, p) = z := by
      have lu : l ≤ u := Subtype.mk_le_mk.2 (by linarith)
      have loc : (lo : ℝ) ≤ hi := by linarith
      let F : ℝ → ℝ := fun q => e (Set.projIcc lo hi loc q, p)
      have cF : Continuous F := ce.comp continuous_projIcc
      have at_ : ∀ q : Band lo hi, F q = e (q, p) := fun q => by simp only [F, Set.projIcc_val]
      obtain ⟨s, hs, es⟩ := intermediate_value_Ioo (show (l : ℝ) ≤ u from lu) cF.continuousOn (show z ∈ Set.Ioo (F l) (F u) by rw [at_, at_]; exact ⟨pl, pu⟩)
      have sin : s ∈ Set.Icc lo hi := ⟨l.2.1.trans hs.1.le, hs.2.le.trans u.2.2⟩
      exact ⟨⟨s, sin⟩, hs, by rw [← at_]; exact es⟩
    have su : (s : ℝ) < u := hs.2
    -- so one over the distance to `s` would have a sum
    let f : ℝ → ℝ := fun q => if hq : q ∈ Set.Icc lo hi then ‖-(x.fst * (h (⟨q, hq⟩, p) / ((e (⟨q, hq⟩, p) - z : ℝ) : ℂ)))‖ else 0
    have fi : IntegrableOn f (Set.Icc lo hi) := by
      have k : Integrable (f ∘ Subtype.val) (evenly lo hi) := ip.norm.congr (.of_forall fun q => by simp only [f, Function.comp, q.2, dite_true])
      rw [evenly] at k
      have := ((MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := lo) (b := hi))).integrable_map_iff (μ := Measure.comap Subtype.val volume) (g := f)).2 k
      rwa [map_comap_subtype_coe measurableSet_Icc] at this
    set c := ‖x.fst‖ * (‖h (q₀, p₀)‖ / 2) / L with hc
    have cp : 0 < c := by have := norm_pos_iff.2 n; positivity
    have big : ∀ q ∈ Set.Ioc (s : ℝ) u, c * (q - s)⁻¹ ≤ f q := fun q hq => by
      have hq' : q ∈ Set.Icc lo hi := ⟨s.2.1.trans hq.1.le, hq.2.trans u.2.2⟩
      have hs1 : (q₀ : ℝ) - d < s := hs.1
      have hq2 : q ≤ q₀ + d := hq.2
      have h1 : ‖h (q₀, p₀)‖ / 2 < ‖h (⟨q, hq'⟩, p)‖ := hAB (hr (by rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> simp only <;> linarith [hq.1])) pB
      have h2 : 0 < e (⟨q, hq'⟩, p) - z := by rw [← es]; exact sub_pos.2 (up p (Subtype.mk_lt_mk.2 hq.1 : s < ⟨q, hq'⟩))
      have h3 : e (⟨q, hq'⟩, p) - z ≤ L * (q - s) := by
        have := lip p ⟨q, hq'⟩ s
        rw [es, abs_of_pos h2, abs_of_pos (sub_pos.2 hq.1)] at this; exact this
      simp only [f, hq', dite_true, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le]
      have h4 := sub_pos.2 hq.1
      calc c * (q - s)⁻¹ = ‖x.fst‖ * ((‖h (q₀, p₀)‖ / 2) / (L * (q - s))) := by rw [hc]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (norm_nonneg _) h1.le h2 h3) (norm_nonneg _)
    have bad : IntervalIntegrable (fun q => (q - (s : ℝ))⁻¹) volume s u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le su.le]
      have m : IntegrableOn (fun q => c⁻¹ * f q) (Set.Ioc (s : ℝ) u) := (fi.mono_set fun q hq => ⟨s.2.1.trans hq.1.le, hq.2.trans u.2.2⟩).const_mul _
      refine Integrable.mono' m (by fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun q hq => ?_))
      rw [Real.norm_of_nonneg (inv_nonneg.2 (sub_pos.2 hq.1).le)]
      have := mul_le_mul_of_nonneg_left (big q hq) (inv_nonneg.2 cp.le)
      rwa [← mul_assoc, inv_mul_cancel₀ cp.ne', one_mul] at this
    rw [intervalIntegrable_sub_inv_iff] at bad
    rcases bad with k | k
    · exact su.ne k
    · exact k Set.left_mem_uIcc
  have s0 : x.snd = 0 := by
    refine Lp.ext ?_
    filter_upwards [ξ, Lp.coeFn_zero ℂ 2 (All lo hi ν)] with y h1 h2
    rw [h1, h2, x0]; simp
  calc x = WithLp.toLp 2 (x.fst, x.snd) := rfl
    _ = 0 := by rw [x0, s0]; rfl
end band

end E8Transitions.OpenOrClosed
