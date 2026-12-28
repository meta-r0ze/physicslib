import E8Transitions.InSpace

/-!
# Light that moves, in the same pulse as the pair

In `OutForGood` and `InSpace` the light is one state that stays. Here the two waves of light have any momentum `y`, each with its own bill, so they move as the pair does. The light goes over to the pair with the amplitude `h y z`, from each momentum `y` of the light to each momentum `z` of the pair, and back. All of it is in one pulse, to all orders.

* `leaves_from`: a history that ends as a free path met the light at some time. Take the light that it met, and start with this alone. **Then the amplitude to find the free pair later goes to the square of its size, so it is not zero.**
* `waves_leave`: for light and pairs on any momenta.
* `light_waves_leave`: **so there are two waves of light, with no matter at all, a part of which ends as a pair that never comes back.** This is in all three directions of space, for each coupling that the packet sees.

**What it says and what not.** There is such light, for each packet of pairs that the coupling sees. It is not said for each packet of light: most of it goes by with no event. How much goes over is not said. The coupling `h` is given and continuous. Its size comes from the one number of `OneNumber`, and `SilentPair.formula` has it to second order where the bills agree.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace E8Transitions.MovingLights
open Filter Topology MeasureTheory OutForGood InSpace

/-- **The light that a free path met.** `P` reads the light. -/
theorem leaves_from {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {H H₀ : K →L[ℂ] K} (h : IsSelfAdjoint H) (h₀ : IsSelfAdjoint H₀) {ψ : ℝ → K}
    (free : ∀ t, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) {C : ℝ} (thin : ∀ t, 1 ≤ t → ‖(H - H₀) (ψ t)‖ ≤ C / t ^ 2) {P : K →L[ℂ] K} (reads : IsSelfAdjoint P) (once_ : P * P = P)
    (only : ∀ ξ, P ξ = 0 → P (H ξ) = 0 → (H - H₀) ξ = 0) (seen : (H - H₀) (ψ 0) ≠ 0) :
    ∃ l : K, l ≠ 0 ∧ P l = l ∧ ∃ t₀ : ℝ, Tendsto (fun s => inner ℂ (turn H s l) (ψ (s + t₀))) atTop (𝓝 ((‖l‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨φ, hφ⟩ := ends_as h free thin
  obtain ⟨t₀, ne⟩ := must_meet h₀ free hφ P only seen
  have pp : ∀ v, P (P v) = P v := fun v => congrArg (fun A : K →L[ℂ] K => A v) once_
  refine ⟨P (turn H t₀ φ), ne, pp _, t₀, ?_⟩
  have inn : ∀ s, inner ℂ (turn H s (P (turn H t₀ φ))) (turn H (s + t₀) φ) = ((‖P (turn H t₀ φ)‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [turn_add, mul_apply_eq_comp, ContinuousLinearMap.inner_map_map_of_mem_unitary (turn_unitary h s)]
    have sym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 reads) (P (turn H t₀ φ)) (turn H t₀ φ)
    change inner ℂ (P (P (turn H t₀ φ))) (turn H t₀ φ) = inner ℂ (P (turn H t₀ φ)) (P (turn H t₀ φ)) at sym
    rw [pp] at sym
    rw [sym]
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P (turn H t₀ φ))
    rw [this]; push_cast; rfl
  have gap : Tendsto (fun s => inner ℂ (turn H s (P (turn H t₀ φ))) (ψ (s + t₀) - turn H (s + t₀) φ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => ‖P (turn H t₀ φ)‖ * ‖turn H (s + t₀) φ - ψ (s + t₀)‖) (fun s => ?_) ?_
    · refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [turn_norm h, norm_sub_rev]
    · simpa using (hφ.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)).const_mul ‖P (turn H t₀ φ)‖
  have := gap.add_const (((‖P (turn H t₀ φ)‖ ^ 2 : ℝ) : ℂ))
  rw [zero_add] at this
  refine this.congr fun s => ?_
  rw [inner_sub_right, inn, sub_add_cancel]

section Waves
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (κ : Measure Y) [IsFiniteMeasure κ]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Two waves of light with any momenta in `Y`, or a pair with any momenta in `X`. -/
abbrev Both := WithLp 2 (Pair κ × Pair μ)

variable {κ μ}

/-- What the light at each momentum sees of a pair. -/
def sees (h : C(Y, Pair μ)) : Pair μ →L[ℂ] C(Y, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun y => inner ℂ (h y) g, by fun_prop⟩
      map_add' := fun g g' => by ext y; exact inner_add_right (𝕜 := ℂ) (h y) g g'
      map_smul' := fun c g => by ext y; exact (inner_smul_right (𝕜 := ℂ) (h y) g c).trans rfl } ‖h‖ fun g => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.norm_coe_le_norm y) (norm_nonneg _))

/-- From the pair to the light. The way back is its adjoint. -/
def down (h : C(Y, Pair μ)) : Pair μ →L[ℂ] Pair κ := ContinuousMap.toLp 2 κ ℂ ∘L sees h

def box2 (A : Pair κ × Pair μ →L[ℂ] Pair κ × Pair μ) : Both κ μ →L[ℂ] Both κ μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (Pair κ) (Pair μ)).symm.toContinuousLinearMap ∘L A ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ (Pair κ) (Pair μ)).toContinuousLinearMap

variable (κ μ) in
/-- Each momentum of the light and of the pair with its own bill. -/
def apart2 (ℓ : C(Y, ℂ)) (E : C(X, ℂ)) : Both κ μ →L[ℂ] Both κ μ := box2 ((each κ ℓ ∘L ContinuousLinearMap.fst ℂ _ _).prod (each μ E ∘L ContinuousLinearMap.snd ℂ _ _))

/-- The meeting. -/
def meet2 (T : Pair μ →L[ℂ] Pair κ) : Both κ μ →L[ℂ] Both κ μ := box2 ((T ∘L ContinuousLinearMap.snd ℂ _ _).prod (ContinuousLinearMap.adjoint T ∘L ContinuousLinearMap.fst ℂ _ _))

variable (κ μ) in
/-- What is light. -/
def isLight : Both κ μ →L[ℂ] Both κ μ := box2 ((ContinuousLinearMap.fst ℂ _ _).prod 0)

theorem apart2_apply (ℓ : C(Y, ℂ)) (E : C(X, ℂ)) (x : Both κ μ) : apart2 κ μ ℓ E x = WithLp.toLp 2 (each κ ℓ x.fst, each μ E x.snd) := rfl
theorem meet2_apply (T : Pair μ →L[ℂ] Pair κ) (x : Both κ μ) : meet2 T x = WithLp.toLp 2 (T x.snd, ContinuousLinearMap.adjoint T x.fst) := rfl
theorem isLight_apply (x : Both κ μ) : isLight κ μ x = WithLp.toLp 2 (x.fst, 0) := rfl

theorem self_of {A : Both κ μ →L[ℂ] Both κ μ} (h : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) : IsSelfAdjoint A := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 h

theorem apart2_self {ℓ : C(Y, ℂ)} {E : C(X, ℂ)} (rl : ∀ y, star (ℓ y) = ℓ y) (rE : ∀ x, star (E x) = E x) : IsSelfAdjoint (apart2 κ μ ℓ E) := self_of fun x y => by
  have a := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (each_adjoint (μ := κ) ℓ rl)) x.fst y.fst
  have b := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (each_adjoint (μ := μ) E rE)) x.snd y.snd
  rw [apart2_apply, apart2_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) a b

theorem meet2_self (T : Pair μ →L[ℂ] Pair κ) : IsSelfAdjoint (meet2 T) := self_of fun x y => by
  rw [meet2_apply, meet2_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (T x.snd) y.fst + inner ℂ (ContinuousLinearMap.adjoint T x.fst) y.snd = inner ℂ x.fst (T y.snd) + inner ℂ x.snd (ContinuousLinearMap.adjoint T y.fst)
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

theorem isLight_self : IsSelfAdjoint (isLight κ μ) := self_of fun x y => by
  rw [isLight_apply, isLight_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ x.fst y.fst + inner ℂ (0 : Pair μ) y.snd = inner ℂ x.fst y.fst + inner ℂ x.snd (0 : Pair μ)
  rw [inner_zero_left, inner_zero_right]

/-- The free path of a pair, with no light. -/
def goes_off (E g : C(X, ℂ)) (t : ℝ) : Both κ μ := WithLp.toLp 2 (0, turn (each μ E) t (packet g))

theorem goes_off_deriv (ℓ : C(Y, ℂ)) (E g : C(X, ℂ)) (t : ℝ) : HasDerivAt (goes_off (κ := κ) (μ := μ) E g) ((-Complex.I) • apart2 κ μ ℓ E (goes_off E g t)) t := by
  let j : Pair μ →L[ℂ] Both κ μ := (WithLp.prodContinuousLinearEquiv 2 ℂ (Pair κ) (Pair μ)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ (Pair κ) (Pair μ)
  have d := (j.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_deriv (each μ E) (packet g) t)
  refine d.congr_deriv ?_
  change WithLp.toLp 2 ((0 : Pair κ), (-Complex.I) • each μ E (turn (each μ E) t (packet g))) = (-Complex.I) • WithLp.toLp 2 (each κ ℓ 0, each μ E (turn (each μ E) t (packet g)))
  rw [map_zero, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]

/-- **Two waves of light that move, and a pair that leaves for good.** -/
theorem waves_leave [κ.IsOpenPosMeasure] {ℓ : C(Y, ℂ)} {E : C(X, ℂ)} (rl : ∀ y, star (ℓ y) = ℓ y) (rE : ∀ x, star (E x) = E x) (h : C(Y, Pair μ)) (g : C(X, ℂ)) {C : ℝ}
    (thin : ∀ y, ∀ t : ℝ, 1 ≤ t → ‖inner ℂ (h y) (turn (each μ E) t (packet g))‖ ≤ C / t ^ 2) {y₀ : Y} (seen : inner ℂ (h y₀) (packet (μ := μ) g) ≠ 0) :
    ∃ l : Pair κ, l ≠ 0 ∧ ∃ t₀ : ℝ, Tendsto (fun s => inner ℂ (turn (apart2 κ μ ℓ E + meet2 (down h)) s (WithLp.toLp 2 (l, 0) : Both κ μ)) (goes_off E g (s + t₀))) atTop (𝓝 ((‖l‖ ^ 2 : ℝ) : ℂ)) := by
  have sa := apart2_self (κ := κ) (μ := μ) rl rE
  have dif : ∀ x : Both κ μ, (apart2 κ μ ℓ E + meet2 (down (κ := κ) h) - apart2 κ μ ℓ E) x = meet2 (down (κ := κ) h) x := fun x => by rw [add_sub_cancel_left]
  have on_path : ∀ t, meet2 (down (κ := κ) h) (goes_off (κ := κ) E g t) = WithLp.toLp 2 (down (κ := κ) h (turn (each μ E) t (packet g)), 0) := fun t => by
    rw [meet2_apply]
    change WithLp.toLp 2 (_, ContinuousLinearMap.adjoint (down (κ := κ) h) (0 : Pair κ)) = _
    rw [map_zero]; rfl
  have thin' : ∀ t : ℝ, 1 ≤ t → ‖(apart2 κ μ ℓ E + meet2 (down (κ := κ) h) - apart2 κ μ ℓ E) (goes_off E g t)‖ ≤ ‖(ContinuousMap.toLp 2 κ ℂ : C(Y, ℂ) →L[ℂ] Pair κ)‖ * |C| / t ^ 2 := fun t ht => by
    rw [dif, on_path, WithLp.norm_toLp_fst, down, ContinuousLinearMap.comp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (by positivity)).2 fun y => (thin y t ht).trans ?_) (norm_nonneg _)
    exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  -- no light now and none coming: the meeting does nothing
  have only : ∀ ξ : Both κ μ, isLight κ μ ξ = 0 → isLight κ μ ((apart2 κ μ ℓ E + meet2 (down (κ := κ) h)) ξ) = 0 → (apart2 κ μ ℓ E + meet2 (down (κ := κ) h) - apart2 κ μ ℓ E) ξ = 0 := fun ξ h1 h2 => by
    have a : ξ.fst = 0 := congrArg (fun x : Both κ μ => x.fst) h1
    have b : each κ ℓ ξ.fst + down (κ := κ) h ξ.snd = 0 := congrArg (fun x : Both κ μ => x.fst) h2
    rw [a, map_zero, zero_add] at b
    rw [dif, meet2_apply, a, b, map_zero]; rfl
  have seen' : (apart2 κ μ ℓ E + meet2 (down (κ := κ) h) - apart2 κ μ ℓ E) (goes_off E g 0) ≠ 0 := by
    rw [dif, on_path, turn_zero, one_apply_eq_self]
    intro z
    have c : down (κ := κ) h (packet g) = 0 := congrArg (fun x : Both κ μ => x.fst) z
    have inj := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) κ (E := ℂ)
    have : sees h (packet g) = 0 := inj (by rw [map_zero]; exact c)
    exact seen (congrArg (fun f : C(Y, ℂ) => f y₀) this)
  obtain ⟨l, l0, lP, t₀, lim⟩ := leaves_from (sa.add (meet2_self (down (κ := κ) h))) sa (goes_off_deriv ℓ E g) thin' isLight_self (ContinuousLinearMap.ext fun x => rfl) only seen'
  have e : l = WithLp.toLp 2 (l.fst, 0) := by rw [← isLight_apply, lP]
  have n : ‖l‖ = ‖l.fst‖ := (congrArg norm e).trans (WithLp.norm_toLp_fst _ _ _ _)
  refine ⟨l.fst, fun z => l0 (by rw [e, z]; rfl), t₀, ?_⟩
  rw [← e, ← n]; exact lim
end Waves

section Space
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (κ : Measure Y) [IsFiniteMeasure κ] [κ.IsOpenPosMeasure]
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] (ν : Measure P) [IsFiniteMeasure ν] {lo hi : ℝ}

/-- The coupling as a state of the pair for each momentum of the light. -/
def coupling (h : ℝ → Y × P → ℂ) (ch : Continuous fun z : ℝ × Y × P => h z.1 z.2) : C(Y, Pair (All lo hi ν)) :=
  (⟨_, (ContinuousMap.toLp 2 (All lo hi ν) ℂ : C(Band lo hi × P, ℂ) →L[ℂ] _).continuous⟩ : C(C(Band lo hi × P, ℂ), Pair (All lo hi ν))).comp
    (ContinuousMap.curry ⟨fun w : Y × (Band lo hi × P) => h w.2.1 (w.1, w.2.2), ch.comp (by fun_prop : Continuous fun w : Y × (Band lo hi × P) => ((w.2.1 : ℝ), (w.1, w.2.2)))⟩)

theorem each_y {h : ℝ → Y × P → ℂ} (ch : Continuous fun z : ℝ × Y × P => h z.1 z.2) (y : Y) : Continuous fun z : ℝ × P => h z.1 (y, z.2) := ch.comp (by fun_prop : Continuous fun z : ℝ × P => (z.1, (y, z.2)))

theorem coupling_at {h : ℝ → Y × P → ℂ} (ch : Continuous fun z : ℝ × Y × P => h z.1 z.2) (y : Y) : coupling (lo := lo) (hi := hi) ν h ch y = packet (onAll (fun q p => h q (y, p)) (each_y ch y)) := rfl

/-- What the light at `y` sees of the path is a sum of overlaps along the axis. -/
theorem lap_y {E : ℝ → P → ℝ} (cE : Continuous fun z : ℝ × P => (E z.1 z.2 : ℂ)) {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) {g : ℝ → P → ℂ} {h : ℝ → Y × P → ℂ}
    (cg : Continuous fun z : ℝ × P => g z.1 z.2) (ch : Continuous fun z : ℝ × Y × P => h z.1 z.2) (inside : ∀ q, q ∉ Set.Ioo a b → ∀ p, g q p = 0) (y : Y) (t : ℝ) :
    inner ℂ (coupling (lo := lo) (hi := hi) ν h ch y) (turn (each (All lo hi ν) (onAll (fun q p => (E q p : ℂ)) cE)) t (packet (onAll g cg))) =
      ∫ p, wave (fun q => E q p) a b (fun q => star (h q (y, p)) * g q p) t ∂ν := by
  rw [coupling_at]; exact lap_all ν cE hlo hab hhi cg (each_y ch y) inside t

/-- **In space.** `q` is the momentum of the pair along an axis, `p` the rest, and `y` the momenta of the light. The slopes of the coupling times the packet are `G₁` and `G₂`. -/
theorem light_waves_leave {ℓ : C(Y, ℂ)} (rl : ∀ y, star (ℓ y) = ℓ y) {E v v₁ v₂ : ℝ → P → ℝ} {g : ℝ → P → ℂ} {h : ℝ → Y × P → ℂ} {G₁ G₂ : ℝ → Y × P → ℂ}
    (s : Smooth (fun q (w : Y × P) => E q w.2) (fun q w => v q w.2) (fun q w => v₁ q w.2) (fun q w => v₂ q w.2) (fun q w => star (h q w) * g q w.2) G₁ G₂)
    (cE : Continuous fun z : ℝ × P => (E z.1 z.2 : ℂ)) (cg : Continuous fun z : ℝ × P => g z.1 z.2) (ch : Continuous fun z : ℝ × Y × P => h z.1 z.2)
    {a b : ℝ} (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) (up : ∀ q ∈ Set.Icc a b, ∀ p, 0 < v q p) (inside : ∀ q, q ∉ Set.Ioo a b → ∀ p, g q p = 0)
    {y₀ : Y} (seen : ∫ p, (∫ q in a..b, star (h q (y₀, p)) * g q p) ∂ν ≠ 0) :
    ∃ l : Pair κ, l ≠ 0 ∧ ∃ t₀ : ℝ, Tendsto (fun r => inner ℂ (turn (apart2 κ (All lo hi ν) ℓ (onAll (fun q p => (E q p : ℂ)) cE) + meet2 (down (coupling ν h ch))) r (WithLp.toLp 2 (l, 0) : Both κ (All lo hi ν)))
      (goes_off (onAll (fun q p => (E q p : ℂ)) cE) (onAll g cg) (r + t₀))) atTop (𝓝 ((‖l‖ ^ 2 : ℝ) : ℂ)) := by
  have za : ∀ w : Y × P, star (h a w) * g a w.2 = 0 := fun w => by rw [inside a (by simp), mul_zero]
  have zb : ∀ w : Y × P, star (h b w) * g b w.2 = 0 := fun w => by rw [inside b (by simp), mul_zero]
  have za' : ∀ w, G₁ a w = 0 := fun w =>
    (uniqueDiffWithinAt_Iic a).eq_deriv _ (s.dG w a).hasDerivWithinAt ((hasDerivWithinAt_const a _ (0 : ℂ)).congr (fun q hq => by rw [inside q (fun k => absurd k.1 (not_lt.2 hq)), mul_zero]) (za w))
  have zb' : ∀ w, G₁ b w = 0 := fun w =>
    (uniqueDiffWithinAt_Ici b).eq_deriv _ (s.dG w b).hasDerivWithinAt ((hasDerivWithinAt_const b _ (0 : ℂ)).congr (fun q hq => by rw [inside q (fun k => absurd k.2 (not_lt.2 hq)), mul_zero]) (zb w))
  obtain ⟨C, hC⟩ := thin_all s hab (fun q hq w => up q hq w.2) za zb za' zb'
  refine waves_leave rl (fun z => Complex.conj_ofReal _) (coupling ν h ch) (onAll g cg) (C := C * ν.real Set.univ) (fun y t ht => ?_) (y₀ := y₀) ?_
  · rw [lap_y ν cE hlo hab hhi cg ch inside]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun p => hC (y, p) t ht)).trans_eq ?_
    ring
  · have := lap_y ν cE hlo hab hhi cg ch inside y₀ 0
    rw [turn_zero, one_apply_eq_self] at this
    rw [this]; simpa [wave] using seen
end Space

end E8Transitions.MovingLights
