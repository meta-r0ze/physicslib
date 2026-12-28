import E8Transitions.OutForGood
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Does the pair part in all three directions of space?

`OutForGood` has a pair that moves along one axis. Here the two have the momenta `k` and `−k` in space. The packet is narrow or wide in each direction. `q` is the part of `k` along an axis, and `p` is all the rest: the two parts across, and the kind of the pair if there are several kinds.

* `thin_all`: if the rate rises with `q` over the whole packet, the overlap falls off as the square of the time, **with one number for all `p`**.
* `leaves_in_space`: so the result of `OutForGood` holds in space. Two waves of light go over to a pair that leaves for good, with an amplitude that is not zero, to all orders.
* `box`: **for the matter of `RootHop` there is such a packet around each momentum along an axis**, with room in all three directions. `matter_leaves`: so there the whole statement holds with no premise on the rate.

**Several pairs.** `p` can count the pairs that the same light can go over to. Then `leaves_in_space` says that **each of them gets a part that never comes back**, if the light sees it at all. No pair takes all.

**Limits.** The light is one state. The two do not act on each other after the event (`StaysTogether` says when they do not part). The light goes to one pair at a time here. Many units of light and many pairs at once are `FallInStep` and `Brightest`.
-/

noncomputable section
namespace E8Transitions.InSpace
open Filter Topology MeasureTheory OutForGood

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- The rate, its three slopes along `q`, and the packet with its two slopes, all smooth in `q` and continuous in `q` and `p` together. -/
structure Smooth (E v v₁ v₂ : ℝ → P → ℝ) (G G₁ G₂ : ℝ → P → ℂ) : Prop where
  rise : ∀ p q, HasDerivAt (fun q => E q p) (v q p) q
  dv : ∀ p q, HasDerivAt (fun q => v q p) (v₁ q p) q
  ddv : ∀ p q, HasDerivAt (fun q => v₁ q p) (v₂ q p) q
  dG : ∀ p q, HasDerivAt (fun q => G q p) (G₁ q p) q
  ddG : ∀ p q, HasDerivAt (fun q => G₁ q p) (G₂ q p) q
  c0 : Continuous fun z : ℝ × P => v z.1 z.2
  c1 : Continuous fun z : ℝ × P => v₁ z.1 z.2
  c2 : Continuous fun z : ℝ × P => v₂ z.1 z.2
  C0 : Continuous fun z : ℝ × P => G z.1 z.2
  C1 : Continuous fun z : ℝ × P => G₁ z.1 z.2
  C2 : Continuous fun z : ℝ × P => G₂ z.1 z.2

/-- **One number for all `p`.** -/
theorem thin_all {E v v₁ v₂ : ℝ → P → ℝ} {G G₁ G₂ : ℝ → P → ℂ} (s : Smooth E v v₁ v₂ G G₁ G₂) {a b : ℝ} (hab : a ≤ b) (up : ∀ q ∈ Set.Icc a b, ∀ p, 0 < v q p)
    (za : ∀ p, G a p = 0) (zb : ∀ p, G b p = 0) (za' : ∀ p, G₁ a p = 0) (zb' : ∀ p, G₁ b p = 0) :
    ∃ C : ℝ, ∀ p, ∀ t : ℝ, 1 ≤ t → ‖wave (fun q => E q p) a b (fun q => G q p) t‖ ≤ C / t ^ 2 := by
  have n0 : ∀ z ∈ Set.Icc a b ×ˢ (Set.univ : Set P), ((v z.1 z.2 : ℝ) : ℂ) ≠ 0 := fun z hz => by exact_mod_cast (up z.1 hz.1 z.2).ne'
  have cont : ContinuousOn (fun z : ℝ × P => twice (fun q => G q z.2) (fun q => G₁ q z.2) (fun q => G₂ q z.2) (fun q => v q z.2) (fun q => v₁ q z.2) (fun q => v₂ q z.2) z.1) (Set.Icc a b ×ˢ Set.univ) := by
    have e0 := Complex.continuous_ofReal.comp s.c0
    have e1 := Complex.continuous_ofReal.comp s.c1
    have e2 := Complex.continuous_ofReal.comp s.c2
    have g0 := s.C0
    have g1 := s.C1
    have g2 := s.C2
    simp only [Function.comp_def] at e0 e1 e2
    unfold twice next
    refine ContinuousOn.div (ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun z hz => pow_ne_zero 2 (pow_ne_zero 2 (n0 z hz))) e0.continuousOn)
      (ContinuousOn.mul (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun z hz => pow_ne_zero 2 (n0 z hz)) e1.continuousOn)) (Continuous.continuousOn (by fun_prop)) fun z hz => pow_ne_zero 2 (n0 z hz)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn cont
  have sl (p : P) {β : Type} [TopologicalSpace β] {f : ℝ × P → β} (hf : Continuous f) : Continuous fun q => f (q, p) := hf.comp (by fun_prop)
  refine ⟨M * |b - a|, fun p t ht => (thin_by (s.rise p) (s.dv p) (s.ddv p) (sl p s.c2) (s.dG p) (s.ddG p) (sl p s.C2) hab (fun q hq => up q hq p) (za p) (zb p) (za' p) (zb' p) ht).trans ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := fun q => (‖twice (fun q => G q p) (fun q => G₁ q p) (fun q => G₂ q p) (fun q => v q p) (fun q => v₁ q p) (fun q => v₂ q p) q‖ : ℝ)) fun q hq => by
    rw [norm_norm]
    refine hM (q, p) ⟨?_, trivial⟩
    rw [Set.uIoc_of_le hab] at hq; exact ⟨hq.1.le, hq.2⟩
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans this) (by positivity)

variable [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] (ν : Measure P) [IsFiniteMeasure ν] {lo hi : ℝ}

/-- The momenta: along the axis, and the rest. -/
abbrev All (lo hi : ℝ) (ν : Measure P) : Measure (Band lo hi × P) := (evenly lo hi).prod ν

/-- A function on the band and the rest. -/
def onAll (f : ℝ → P → ℂ) (cf : Continuous fun z : ℝ × P => f z.1 z.2) : C(Band lo hi × P, ℂ) := ⟨fun z => f z.1 z.2, cf.comp (by fun_prop : Continuous fun z : Band lo hi × P => ((z.1 : ℝ), z.2))⟩

/-- The overlap is a sum of overlaps along the axis. -/
theorem lap_all {E : ℝ → P → ℝ} (cE : Continuous fun z : ℝ × P => (E z.1 z.2 : ℂ)) {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) {g h : ℝ → P → ℂ}
    (cg : Continuous fun z : ℝ × P => g z.1 z.2) (ch : Continuous fun z : ℝ × P => h z.1 z.2) (inside : ∀ q, q ∉ Set.Ioo a b → ∀ p, g q p = 0) (t : ℝ) :
    inner ℂ (packet (onAll h ch) : Pair (All lo hi ν)) (turn (each (All lo hi ν) (onAll (fun q p => (E q p : ℂ)) cE)) t (packet (onAll g cg))) =
      ∫ p, wave (fun q => E q p) a b (fun q => star (h q p) * g q p) t ∂ν := by
  let F : Band lo hi × P → ℂ := fun z => star (h z.1 z.2) * g z.1 z.2 * Complex.exp (((-t * E z.1 z.2 : ℝ) : ℂ) * Complex.I)
  have cF : Continuous F := by
    have i : Continuous fun z : Band lo hi × P => ((z.1 : ℝ), z.2) := by fun_prop
    have c1 := cg.comp i
    have c2 := ch.comp i
    have c3 := cE.comp i
    simp only [Function.comp_def] at c1 c2 c3
    have : F = fun z => star (h z.1 z.2) * g z.1 z.2 * Complex.exp (-(t : ℂ) * (E z.1 z.2 : ℂ) * Complex.I) := by funext z; simp only [F]; push_cast; rfl
    rw [this]
    exact (c2.star.mul c1).mul (Complex.continuous_exp.comp ((continuous_const.mul c3).mul continuous_const))
  rw [L2.inner_def]
  have e : ∫ z, inner ℂ ((packet (onAll h ch) : Pair (All lo hi ν)) z) ((turn (each (All lo hi ν) (onAll (fun q p => (E q p : ℂ)) cE)) t (packet (onAll g cg)) : Pair (All lo hi ν)) z) ∂(All lo hi ν) = ∫ z, F z ∂(All lo hi ν) := by
    refine integral_congr_ae ?_
    filter_upwards [free_path (onAll (fun q p => (E q p : ℂ)) cE) (onAll g cg) t, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (All lo hi ν) (onAll h ch)] with z h1 h2
    rw [h1, packet, h2]
    change Complex.exp (-((t : ℂ) * (E z.1 z.2 : ℂ)) * Complex.I) * g z.1 z.2 * star (h z.1 z.2) = star (h z.1 z.2) * g z.1 z.2 * Complex.exp (((-t * E z.1 z.2 : ℝ) : ℂ) * Complex.I)
    rw [show ((-t * E z.1 z.2 : ℝ) : ℂ) = -((t : ℂ) * (E z.1 z.2 : ℂ)) by push_cast; ring, mul_assoc, mul_comm]
    ring
  have int : Integrable F (All lo hi ν) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cF.continuousOn
    exact Integrable.of_bound cF.aestronglyMeasurable M (.of_forall fun z => hM z trivial)
  rw [e, integral_prod_symm _ int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change ∫ q : Band lo hi, (fun q : ℝ => star (h q p) * g q p * Complex.exp (((-t * E q p : ℝ) : ℂ) * Complex.I)) q ∂(evenly lo hi) = wave (fun q => E q p) a b (fun q => star (h q p) * g q p) t
  rw [evenly, integral_subtype_comap measurableSet_Icc (fun q : ℝ => star (h q p) * g q p * Complex.exp (((-t * E q p : ℝ) : ℂ) * Complex.I)), wave, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Set.Icc_subset_Icc hlo hhi) fun q hq => ?_
  rw [inside q (fun k => hq.2 (Set.Ioo_subset_Icc_self k)) p, mul_zero, zero_mul]

/-- **In space the pair leaves for good.** `G` is the packet times the coupling. -/
theorem leaves_in_space {E v v₁ v₂ : ℝ → P → ℝ} {g h : ℝ → P → ℂ} {G₁ G₂ : ℝ → P → ℂ} (s : Smooth E v v₁ v₂ (fun q p => star (h q p) * g q p) G₁ G₂) (cE : Continuous fun z : ℝ × P => (E z.1 z.2 : ℂ))
    (cg : Continuous fun z : ℝ × P => g z.1 z.2) (ch : Continuous fun z : ℝ × P => h z.1 z.2) {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) (up : ∀ q ∈ Set.Icc a b, ∀ p, 0 < v q p)
    (inside : ∀ q, q ∉ Set.Ioo a b → ∀ p, g q p = 0) (seen : ∫ p, (∫ q in a..b, star (h q p) * g q p) ∂ν ≠ 0) (ε : ℝ) :
    ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun r => inner ℂ (turn (alone (All lo hi ν) ε (onAll (fun q p => (E q p : ℂ)) cE) + meet (packet (onAll h ch))) r (light : World (All lo hi ν)))
      (out (onAll (fun q p => (E q p : ℂ)) cE) (onAll g cg) (r + t₀))) atTop (𝓝 c) := by
  have za : ∀ p, star (h a p) * g a p = 0 := fun p => by rw [inside a (by simp), mul_zero]
  have zb : ∀ p, star (h b p) * g b p = 0 := fun p => by rw [inside b (by simp), mul_zero]
  have za' : ∀ p, G₁ a p = 0 := fun p =>
    (uniqueDiffWithinAt_Iic a).eq_deriv _ (s.dG p a).hasDerivWithinAt ((hasDerivWithinAt_const a _ (0 : ℂ)).congr (fun q hq => by rw [inside q (fun k => absurd k.1 (not_lt.2 hq)), mul_zero]) (za p))
  have zb' : ∀ p, G₁ b p = 0 := fun p =>
    (uniqueDiffWithinAt_Ici b).eq_deriv _ (s.dG p b).hasDerivWithinAt ((hasDerivWithinAt_const b _ (0 : ℂ)).congr (fun q hq => by rw [inside q (fun k => absurd k.2 (not_lt.2 hq)), mul_zero]) (zb p))
  obtain ⟨C, hC⟩ := thin_all s hab up za zb za' zb'
  refine leaves_of ε _ _ (fun z => Complex.conj_ofReal _) _ (C := C * ν.real Set.univ) (fun t ht => ?_) ?_
  · rw [lap_all ν cE hlo hab hhi cg ch inside]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun p => hC p t ht)).trans_eq ?_
    ring
  · rw [lap_all ν cE hlo hab hhi cg ch inside]; simpa [wave] using seen

/-! ## The matter of `RootHop` -/

section Slope
variable {Y F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The slope along the axis. -/
def along (f : ℝ × Y → F) (z : ℝ × Y) : F := fderiv ℝ f z (1, 0)

theorem along_smooth {f : ℝ × Y → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (along f) := (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const

theorem along_is {f : ℝ × Y → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (q : ℝ) (y : Y) : HasDerivAt (fun q => f (q, y)) (along f (q, y)) q := by
  have d := (hf.differentiable (by simp) (q, y)).hasFDerivAt
  have l : HasDerivAt (fun q : ℝ => (q, y)) ((1 : ℝ), (0 : Y)) q := (hasDerivAt_id' q).prodMk (hasDerivAt_const q y)
  exact d.comp_hasDerivAt q l
end Slope

/-- The momentum: `q` along the first axis, and two across. -/
def at_ (z : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![z.1, z.2.1, z.2.2]

/-- The rate of matter in space. -/
def matter (m : ℝ) (z : ℝ × ℝ × ℝ) : ℝ := RootHop.rate (RootHop.motion 1 (at_ z)) (RootHop.lift 1 m (at_ z))

theorem matter_smooth {m : ℝ} (hm : 0 < m) : ContDiff ℝ (⊤ : ℕ∞) (matter m) := by
  have c : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun z => at_ z i := fun i => by
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  have l : ContDiff ℝ (⊤ : ℕ∞) fun z => RootHop.lift 1 m (at_ z) := by unfold RootHop.lift; fun_prop
  have v : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun z => RootHop.motion 1 (at_ z) j := fun j => by unfold RootHop.motion; fun_prop
  unfold matter RootHop.rate
  refine ContDiff.sqrt (by fun_prop) fun z => ?_
  have := RootHop.lift_least (m := m) zero_le_one (at_ z)
  have : 0 < RootHop.lift 1 m (at_ z) := by linarith
  positivity

/-- Along the axis it is the rate that is known, and it rises. -/
theorem matter_rises {m : ℝ} (hm : 0 < m) {q : ℝ} (h0 : 0 < q) (h1 : q < Real.pi) : 0 < along (matter m) (q, 0) := by
  have d := along_is (matter_smooth hm) q 0
  have e : (fun q : ℝ => matter m (q, 0)) = SilentPair.omega m := by
    funext q; unfold matter SilentPair.omega
    have : at_ (q, 0) = SilentPair.K q := by funext i; fin_cases i <;> simp [at_, SilentPair.K]
    rw [this]
  rw [e] at d
  rw [d.unique (OpenRoom.rate_deriv hm q)]
  exact OpenRoom.faster hm h0 h1

/-- **A box with room in all directions** in which the rate rises and the coupling does not go to zero. -/
theorem box {m : ℝ} (hm : 0 < m) {q : ℝ} (h0 : 0 < q) (h1 : q < Real.pi) {h : ℝ × ℝ × ℝ → ℂ} (ch : Continuous h) (sees : h (q, 0) ≠ 0) :
    ∃ r > 0, 0 < q - r ∧ q + r < Real.pi ∧ ∀ q' ∈ Set.Icc (q - r) (q + r), ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r, 0 < along (matter m) (q', y) ∧ h (q', y) ≠ 0 := by
  have o : ∀ᶠ z in 𝓝 ((q, 0) : ℝ × ℝ × ℝ), 0 < along (matter m) z ∧ h z ≠ 0 :=
    ((along_smooth (matter_smooth hm)).continuous.continuousAt.eventually (lt_mem_nhds (matter_rises hm h0 h1))).and (ch.continuousAt.eventually_ne sees)
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff_ball.1 o
  refine ⟨min (d / 2) (min (q / 2) ((Real.pi - q) / 2)), by have := sub_pos.2 h1; positivity, ?_, ?_, fun q' hq y hy => hb _ ?_⟩
  · have := (min_le_right (d / 2) _).trans (min_le_left (q / 2) ((Real.pi - q) / 2)); linarith
  · have := (min_le_right (d / 2) _).trans (min_le_right (q / 2) ((Real.pi - q) / 2)); linarith
  · have s := min_le_left (d / 2) (min (q / 2) ((Real.pi - q) / 2))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2]
    · have := Metric.mem_closedBall.1 hy; change dist y 0 < d; linarith

/-- The momenta across, up to `r`. -/
abbrev Across (r : ℝ) := Metric.closedBall (0 : ℝ × ℝ) r

instance (r : ℝ) : CompactSpace (Across r) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 r)

/-- All momenta across alike. -/
def evenAcross (r : ℝ) : Measure (Across r) := Measure.comap Subtype.val volume

instance (r : ℝ) : IsFiniteMeasure (evenAcross r) := ⟨by
  rw [evenAcross, (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply, Set.image_univ, Subtype.range_coe]
  exact measure_closedBall_lt_top⟩

theorem across_pos {r : ℝ} (hr : 0 < r) : evenAcross r ≠ 0 := by
  rw [Ne, ← Measure.measure_univ_eq_zero, evenAcross, (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply, Set.image_univ, Subtype.range_coe]
  exact (Metric.measure_closedBall_pos volume _ hr).ne'

/-- **For matter, in space.** Take any momentum along an axis that the light sees. Then there is a packet of pairs around it, with room in all three directions, that gets a part of the light for good. -/
theorem matter_leaves {m : ℝ} (hm : 0 < m) {q : ℝ} (h0 : 0 < q) (h1 : q < Real.pi) {h : ℝ × ℝ × ℝ → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) (sees : h (q, 0) ≠ 0) (ε : ℝ) :
    ∃ r > 0, ∃ g : ℝ × ℝ × ℝ → ℂ, ∃ (cE : Continuous fun z : ℝ × Across r => ((2 * matter m (z.1, z.2) : ℝ) : ℂ)) (cg : Continuous fun z : ℝ × Across r => g (z.1, z.2)) (ch : Continuous fun z : ℝ × Across r => h (z.1, z.2)),
      ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ (turn (alone (All 0 Real.pi (evenAcross r)) ε (onAll (fun q (p : Across r) => ((2 * matter m (q, p) : ℝ) : ℂ)) cE) + meet (packet (onAll (fun q (p : Across r) => h (q, p)) ch))) s
        (light : World (All 0 Real.pi (evenAcross r)))) (out (onAll (fun q (p : Across r) => ((2 * matter m (q, p) : ℝ) : ℂ)) cE) (onAll (fun q (p : Across r) => g (q, p)) cg) (s + t₀))) atTop (𝓝 c) := by
  obtain ⟨r, r0, lo, hi, good⟩ := box hm h0 h1 hs.continuous sees
  let β : ContDiffBump q := ⟨r / 2, r, by positivity, by linarith⟩
  let g : ℝ × ℝ × ℝ → ℂ := fun z => (β z.1 : ℂ) * h z
  have bs : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℝ × ℝ => (β z.1 : ℂ) := Complex.ofRealCLM.contDiff.comp ((β.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst)
  have gs : ContDiff ℝ (⊤ : ℕ∞) g := bs.mul hs
  let G : ℝ × ℝ × ℝ → ℂ := fun z => star (h z) * g z
  have Gs : ContDiff ℝ (⊤ : ℕ∞) G := (Complex.conjCLE.contDiff.comp hs).mul gs
  let E : ℝ × ℝ × ℝ → ℝ := fun z => 2 * matter m z
  have Es : ContDiff ℝ (⊤ : ℕ∞) E := contDiff_const.mul (matter_smooth hm)
  have i : Continuous fun z : ℝ × Across r => (z.1, (z.2 : ℝ × ℝ)) := by fun_prop
  have s : Smooth (fun q (p : Across r) => E (q, p)) (fun q p => along E (q, p)) (fun q p => along (along E) (q, p)) (fun q p => along (along (along E)) (q, p)) (fun q p => star (h (q, p)) * g (q, p)) (fun q p => along G (q, p)) (fun q p => along (along G) (q, p)) :=
    { rise := fun p q => along_is Es q p
      dv := fun p q => along_is (along_smooth Es) q p
      ddv := fun p q => along_is (along_smooth (along_smooth Es)) q p
      dG := fun p q => along_is Gs q p
      ddG := fun p q => along_is (along_smooth Gs) q p
      c0 := (along_smooth Es).continuous.comp i
      c1 := (along_smooth (along_smooth Es)).continuous.comp i
      c2 := (along_smooth (along_smooth (along_smooth Es))).continuous.comp i
      C0 := Gs.continuous.comp i
      C1 := (along_smooth Gs).continuous.comp i
      C2 := (along_smooth (along_smooth Gs)).continuous.comp i }
  have twiceE : ∀ z, along E z = 2 * along (matter m) z := fun z => by
    have a := along_is Es z.1 z.2
    exact a.unique ((along_is (matter_smooth hm) z.1 z.2).const_mul 2)
  have off : ∀ q', q' ∉ Set.Ioo (q - r) (q + r) → β q' = 0 := fun q' hq => β.zero_of_le_dist (by
    by_contra k; push Not at k
    rw [Real.dist_eq, abs_lt] at k; exact hq ⟨by linarith [k.1], by linarith [k.2]⟩)
  refine ⟨r, r0, g, Complex.continuous_ofReal.comp (Es.continuous.comp i), gs.continuous.comp i, hs.continuous.comp i, leaves_in_space (evenAcross r) s _ _ _ (a := q - r) (b := q + r) lo.le (by linarith) hi.le (fun q' hq p => ?_) (fun q' hq p => ?_) ?_ ε⟩
  · rw [twiceE]; exact mul_pos two_pos (good q' hq p p.2).1
  · change (β q' : ℂ) * h (q', p) = 0
    rw [off q' hq]; simp
  · -- what the light sees is a sum of parts above zero
    have real : ∀ (p : Across r) (q' : ℝ), star (h (q', p)) * g (q', p) = ((β q' * ‖h (q', p)‖ ^ 2 : ℝ) : ℂ) := fun p q' => by
      change (starRingEnd ℂ) (h (q', p)) * ((β q' : ℂ) * h (q', p)) = _
      have := Complex.conj_mul' (h (q', p))
      push_cast; rw [← this]; ring
    have sums : ∀ p : Across r, ∫ q' in (q - r)..(q + r), star (h (q', p)) * g (q', p) = ((∫ q' in (q - r)..(q + r), β q' * ‖h (q', p)‖ ^ 2 : ℝ) : ℂ) := fun p => by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun q' _ => real p q'
    rw [integral_congr_ae (.of_forall sums), integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    have ib : ∀ p : Across r, Continuous fun q' => β q' * ‖h (q', p)‖ ^ 2 := fun p => (β.contDiff (n := 0)).continuous.mul ((hs.continuous.comp (by fun_prop)).norm.pow 2)
    have pos : ∀ p : Across r, 0 < ∫ q' in (q - r)..(q + r), β q' * ‖h (q', p)‖ ^ 2 := fun p => by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ((ib p).intervalIntegrable _ _) (fun q' hq => ?_) (by linarith)
      have b0 : 0 < β q' := β.pos_of_mem_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
      have := norm_pos_iff.2 (good q' ⟨hq.1.le, hq.2.le⟩ p p.2).2
      positivity
    have two : Continuous fun z : Across r × ℝ => β z.2 * ‖h (z.2, (z.1 : ℝ × ℝ))‖ ^ 2 :=
      ((β.contDiff (n := 0)).continuous.comp continuous_snd).mul ((hs.continuous.comp (by fun_prop : Continuous fun z : Across r × ℝ => (z.2, (z.1 : ℝ × ℝ)))).norm.pow 2)
    have cont : Continuous fun p : Across r => ∫ q' in (q - r)..(q + r), β q' * ‖h (q', p)‖ ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : Across r) q' => β q' * ‖h (q', p)‖ ^ 2) two _ _
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
    rw [integral_pos_iff_support_of_nonneg (fun p => (pos p).le) (Integrable.of_bound cont.aestronglyMeasurable M (.of_forall fun p => hM p trivial))]
    rw [show Function.support _ = Set.univ from Set.eq_univ_of_forall fun p => (pos p).ne']
    exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (across_pos r0))

end E8Transitions.InSpace
