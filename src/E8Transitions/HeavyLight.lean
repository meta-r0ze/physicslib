import E8Transitions.OutForGood

/-!
# What becomes of the three waves of light that do not go to rest?

`SilentLight.flat_iff`: of six numbers at a place three cost nothing at rest. The other three do. What are they, and do they last?

* `heavy_cost`: they all have the cost `8` at rest, so with `64` times this (`SilentPair.light_mode`) the rate `16 √2`, about `22.6` times the price of a hop (`heavy_rate`). It is the same for all three.
* `kinds`: each phase on the six links is one that costs nothing and one of these.
* `heavy_vertex`, `lifts`: **one such wave takes a lower wave of matter to the upper one**, already in first order. Two waves of light need the second. For the pattern `pattern` the amplitude is `2√2 (1 − cos q)`, which is zero only at rest.
* `enough`: it has just enough for a pair with some momentum, as long as `2 m < 16 √2`.
* `heavy_ends`: **so it does not last. It ends as a pair that leaves for good**, by `OutForGood`. For matter this heavy or heavier it would last.

**So the light that stays is the light that goes to rest at long waves**: the two polarizations. The heavy waves are gone after a short time, if there is a charge that is lighter than half of them.

**Limits.** At rest, one wave of one pattern, along one axis. The strength of one unit is that of `OneNumber`. That all of it goes is by number (`tools/pair_leaves.py`).
-/

noncomputable section
namespace E8Transitions.HeavyLight
open Matrix E8Action ConcreteFermion PinAction RootHop SilentLight SilentPair Filter Topology

/-- A pattern on the six links with no slope. -/
def Heavy (f : Fin 6 → ℝ) : Prop := ∀ j, ∑ a, f a * six a j = 0

/-- **All three have the cost eight at rest.** -/
theorem heavy_cost {f : Fin 6 → ℝ} (h : Heavy f) : stiffness 0 f = (8 : ℝ) • f := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [six, Fin.sum_univ_succ] at h0 h1 h2
  funext i
  fin_cases i <;> simp [stiffness, triangle, Fin.sum_univ_four] <;> linarith

/-- **Each pattern is a slope and a heavy one.** -/
theorem kinds (f : Fin 6 → ℝ) : ∃ s : Fin 3 → ℝ, Heavy fun a => f a - ∑ j, s j * six a j := by
  refine ⟨fun j => (∑ a, f a * six a j) / 4, fun j => ?_⟩
  fin_cases j <;> simp [six, Fin.sum_univ_succ] <;> ring

/-- The square of the rate at rest is that of `16 √2`. -/
theorem heavy_rate : (64 : ℝ) * 8 = (16 * √2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- One of them. -/
def pattern : Fin 6 → ℝ := ![1, 0, -1, 1, 0, 1]

theorem pattern_heavy : Heavy pattern := fun j => by fin_cases j <;> simp [pattern, six, Fin.sum_univ_succ]

/-- What a pattern at rest does to matter with the momentum `q` along the axis, in first order. For the light that goes this is `SilentPair.vertex`. -/
def vertexAt (f : Fin 6 → ℝ) (q : ℝ) : Spin :=
  ∑ a, let x := q * (six a 0 : ℝ)
       ((-2 * f a : ℝ) : ℂ) • ((Real.cos x : ℂ) • spatial (fun j => six a j / √2) + (Real.sin x : ℂ) • beta)

/-- The vertex of `SilentPair` is this one, with the pattern of a wave across and the midpoint. -/
theorem same_vertex (p : Fin 3) (q : ℝ) : vertex p q = vertexAt (fun a => six a p) (q / 2) := rfl

def strength (q : ℝ) : ℝ := 2 * √2 * (1 - Real.cos q)

/-- **It is one turn across the way.** -/
theorem heavy_vertex (q : ℝ) : vertexAt pattern q = ((-strength q : ℝ) : ℂ) • alpha 1 := by
  have s : (√2 : ℝ) ≠ 0 := by positivity
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : (2 : ℝ) / √2 = √2 := by rw [div_eq_iff s, ss]
  have c : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by exact_mod_cast ss
  have c0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s
  simp only [vertexAt, pattern, six, spatial, strength, Fin.sum_univ_succ]
  simp
  match_scalars <;> (try field_simp; try ring_nf; try simp [pow_two, c]; try ring)

/-- **It takes a lower wave to the upper one**, and nothing of it stays below. -/
theorem lifts {m q : ℝ} {ω : ℂ} {v : Fin 4 → ℂ} (low : H m q *ᵥ v = -ω • v) : H m q *ᵥ (vertexAt pattern q *ᵥ v) = ω • (vertexAt pattern q *ᵥ v) := by
  have a : H m q * vertexAt pattern q = -(vertexAt pattern q * H m q) := by
    have x : H m q = spatial (K (4 * √2 * Real.sin q)) + (lift 1 m (K q) : ℂ) • beta := by rw [H, total, axis]
    have o : spatial (K (4 * √2 * Real.sin q)) = ((4 * √2 * Real.sin q : ℝ) : ℂ) • alpha 0 := by
      simp only [spatial, K, Fin.sum_univ_three, Matrix.cons_val, Complex.ofReal_zero, zero_smul, add_zero]
    have p : alpha 0 * alpha 1 = -(alpha 1 * alpha 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, Matrix.mul_apply, Fin.sum_univ_four]
    have b : beta * alpha 1 = -(alpha 1 * beta) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, beta, Matrix.mul_apply, Fin.sum_univ_four]
    rw [heavy_vertex, x, o]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, p, b, smul_neg, smul_add]
    match_scalars <;> ring
  rw [mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, low, mulVec_smul, neg_smul, neg_neg]

theorem strength_pos {q : ℝ} (h0 : 0 < q) (h1 : q < Real.pi) : 0 < strength q := by
  have : Real.cos q < 1 := by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
  have := sub_pos.2 this
  unfold strength; positivity

/-- **Its bill is that of a pair with some momentum.** -/
theorem enough {m : ℝ} (hm : 0 < m) (light : 2 * m < 16 * √2) : ∃ q, 0 < q ∧ q < Real.pi ∧ 2 * omega m q = 16 * √2 := by
  have cont : Continuous fun q => 2 * omega m q := continuous_const.mul (continuous_iff_continuousAt.2 fun q => (OpenRoom.rate_deriv hm q).continuousAt)
  have at0 : 2 * omega m 0 = 2 * m := by rw [OpenRoom.axis_rate]; simp [OpenRoom.square, Real.sqrt_sq hm.le]
  have atpi : 2 * omega m Real.pi = 2 * (m + 16) := by
    rw [OpenRoom.axis_rate]
    have : OpenRoom.square m Real.pi = (m + 16) ^ 2 := by simp [OpenRoom.square]; ring
    rw [this, Real.sqrt_sq (by linarith)]
  have top : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  obtain ⟨q, ⟨a, b⟩, e⟩ := intermediate_value_Ioo Real.pi_pos.le cont.continuousOn (show 16 * √2 ∈ Set.Ioo ((fun q => 2 * omega m q) 0) ((fun q => 2 * omega m q) Real.pi) from ⟨by simpa only [at0] using light, by simp only [atpi]; linarith⟩)
  exact ⟨q, a, b, e⟩

open OutForGood in
/-- **It ends as a pair that leaves for good.** `g` is any packet of pairs that it sees, and `z` the strength of one unit. -/
theorem heavy_ends {m : ℝ} (hm : 0 < m) {a b : ℝ} (h0 : 0 < a) (hab : a ≤ b) (h1 : b < Real.pi) {g : ℝ → ℂ} (gs : ContDiff ℝ 2 g) (inside : ∀ q, q ∉ Set.Ioo a b → g q = 0) (z : ℝ)
    (seen : ∫ q in a..b, star ((z * strength q : ℝ) : ℂ) * g q ≠ 0) :
    ∃ (ch : Continuous fun q => ((z * strength q : ℝ) : ℂ)) (cE : Continuous fun q => ((2 * omega m q : ℝ) : ℂ)), ∃ t₀ : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => inner ℂ
      (turn (alone _ (16 * √2) (on _ cE) + meet (packet (on _ ch))) s (light : World (evenly (-Real.pi) Real.pi))) (out (on _ cE) (on g gs.continuous) (s + t₀))) atTop (𝓝 c) := by
  have hs : ContDiff ℝ 2 fun q => ((z * strength q : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (show ContDiff ℝ 2 fun q => 2 * √2 * (1 - Real.cos q) by fun_prop))
  exact ⟨hs.continuous, pair_leaves hm h0 hab h1 gs hs inside seen _⟩

end E8Transitions.HeavyLight
