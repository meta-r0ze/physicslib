import E8Action.Link.LightPrice
import Mathlib.Analysis.PSeries

/-!
# How a pair of occupied waves is made

**What changes here** is which waves are occupied. The carriers are the same before and after. That each of the two is a record that persists, in motion, is in `PairRecords`. `Birth` looked for an event that copies a node, and found none. **None is needed. The hop on a link is the event.** It acts on two addresses and on the link between them, and it loses nothing.

**The two branches.** A step with `U + Uᴴ = 2 cos ω` has waves with the phase `ω` and waves with `−ω`. `split`: `U = cos ω − i sin ω N`, with a direction `N` that is Hermitian and has the square one. The upper waves have `N = 1` and the lower ones `N = −1`. Let the lower waves all be taken. Then a carrier that goes from the lower branch to the upper one leaves an empty place behind. **This is two changes in the spectrum, one full place above and one empty place below, and no carrier was made.** So the number of carriers is kept, as `Birth.number_kept` asks, and nothing is copied.

**A change of the links does it.**
* `joins`: if no lower wave of one step has an upper part in another step, the two directions are the same.
* `opens`: a change of all links along an axis by one phase takes the momentum `k` to `k + θ`. For matter with mass that rests, each change that makes it move has another direction. **So a lower wave of the old step has an upper part in the new one, and a pair can be made.**

**What it costs.** The phase `phase k + phase k'` of the two, at least twice the rest phase (`pair_least`).
* `one_light`: one wave of light never has phase to spare for this: `ω(K) ≤ phase k + phase (k − K)`, for every `k` and `K`. The reason is again the triangle of angles.
* `two_lights`: two waves of light that meet head on, each with the phase `μ`, have exactly the phase of a pair at rest, and no momentum.

**Are the lower waves taken?** Two carriers cannot be in one wave (`E8Action.CarrierStatistics.exclusion`). So a state is a set of waves.
* `least_filling`: of all sets the one with exactly the lower waves has the least total phase, and `only_filling`: if no wave has the phase zero it is the only one. So it is the state that `PersistenceMechanics.Selection.selection` leaves, and from it no event goes lower.
* `neutral`: the waves come in opposite pairs, so this set is one half of all waves. If empty and full count as opposite charges, **the state of least phase has no charge**, as a closed lattice needs (`E8Action.ResponseLaw.response_source_neutral`).

**How often?** `chance_eq`: let all links get the phases `θ` in one tick. Of the lower waves at rest the share `(1 − m sin μ / sin ω) / 2` goes up, with `m = mean θ` and `cos ω = m cos μ`. For small `θ` this is near `|θ|² / (12 sin² μ)`. A change of the links that is slow gives less. How the links change is a part of the state and not of the rule.

**When it is safe.** The way back is as likely as the way there. But the two part. `undone_tail`: if the chance that they meet again in the tick `n` is at most `C / n³`, one over the volume that they can be in, then the sum of all chances after the tick `N` goes to zero. So a birth that has lasted long enough stays.

| Requirement | Pillar | In the birth of a pair |
| --- | --- | --- |
| Finiteness | Capacity | Empty upper waves |
| Finiteness | Margin | The pair has parted: `undone_tail` |
| Conservation | Map | Momentum, phase and charge of the whole stay (`KeptStep.kept_turn`). The empty place has the opposite charge |
| Conservation | Protocol | The hop on a link: `joins`, `opens` |
| Causality | Governor | One wave of light is not enough: `one_light`. Two are: `two_lights` |
| Causality | Toll | Two rest phases or more: `pair_least` |

**Premises:** two carriers cannot be in one wave (`E8Action.CarrierStatistics`). The state is the one of least total phase, by selection. Empty and full count as opposite charges. The change of the links in `opens` is the same on all links of an axis and comes in one tick. For the chances: they are at most one over the volume.
-/

noncomputable section
open Matrix Finset Filter Topology InnerProductGeometry
open scoped ComplexOrder
namespace E8Transitions.PairBirth
open E8Action E8Action.ForwardStep E8Action.LightPrice E8Action.TickLight

/-! ## Two branches -/

section general
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The direction of a step. -/
def direction (U : Matrix m m ℂ) (ω : ℝ) : Matrix m m ℂ := (Complex.I / (2 * Real.sin ω)) • (U - Uᴴ)

variable {U V : Matrix m m ℂ} {ω η : ℝ}

omit [Fintype m] in
/-- **The step is `cos ω − i sin ω N`.** -/
theorem split (hs : Real.sin ω ≠ 0) (h : U + Uᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1) : U = (Real.cos ω : ℂ) • 1 - (Complex.I * Real.sin ω) • direction U ω := by
  have s : (Real.sin ω : ℂ) ≠ 0 := by exact_mod_cast hs
  have e : (Complex.I * Real.sin ω) * (Complex.I / (2 * Real.sin ω)) = -(1 / 2) := by
    field_simp; rw [Complex.I_sq]
  rw [direction, smul_smul, e]
  have h' : Uᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1 - U := by rw [← h]; abel
  rw [h']; push_cast; module

omit [Fintype m] [DecidableEq m] in
theorem direction_hermitian : (direction U ω)ᴴ = direction U ω := by
  simp only [direction, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, RCLike.star_def, map_div₀, Complex.conj_I, map_mul, Complex.conj_ofReal, map_ofNat]
  module

theorem direction_square (hs : Real.sin ω ≠ 0) (hU : Uᴴ * U = 1) (h : U + Uᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1) : direction U ω * direction U ω = 1 := by
  have s : (Real.sin ω : ℂ) ≠ 0 := by exact_mod_cast hs
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have q : (U - Uᴴ) * (U - Uᴴ) = (U + Uᴴ) * (U + Uᴴ) - (4 : ℂ) • 1 := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, hU, hU']; module
  have t : (Real.cos ω : ℂ) ^ 2 = 1 - (Real.sin ω : ℂ) ^ 2 := by exact_mod_cast Real.cos_sq' ω
  rw [direction, smul_mul_smul_comm, q, h, smul_mul_smul_comm, mul_one, ← sub_smul, smul_smul]
  have e : Complex.I / (2 * Real.sin ω) * (Complex.I / (2 * Real.sin ω)) * (((2 * Real.cos ω : ℝ) : ℂ) * ((2 * Real.cos ω : ℝ) : ℂ) - 4) = 1 := by
    have d : ((2 * Real.cos ω : ℝ) : ℂ) * ((2 * Real.cos ω : ℝ) : ℂ) - 4 = -(2 * Real.sin ω * (2 * Real.sin ω)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination 4 * t
    rw [d, div_mul_div_comm, Complex.I_mul_I, neg_div, neg_mul_neg, one_div, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero s) (mul_ne_zero two_ne_zero s))]
  rw [e, one_smul]

/-- **If no lower wave has an upper part, the directions are the same.** -/
theorem joins {N N' : Matrix m m ℂ} (hN : Nᴴ = N) (hN' : N'ᴴ = N') (sq : N * N = 1) (sq' : N' * N' = 1) (tr : N.trace = N'.trace) (none : (1 + N') * (1 - N) = 0) : N' = N := by
  have t := congrArg trace none
  simp only [add_mul, mul_sub, mul_one, one_mul, trace_add, trace_sub, trace_zero] at t
  have c : (N * N').trace = (N' * N).trace := trace_mul_comm _ _
  have z : ((N' - N)ᴴ * (N' - N)).trace = 0 := by
    rw [conjTranspose_sub, hN, hN']
    simp only [sub_mul, mul_sub, sq, sq', trace_sub, c]
    linear_combination 2 * t + 2 * tr
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 z)
end general

/-! ## Matter with mass -/

theorem pair_blocks (μ : ℝ) (k : Fin 3 → ℝ) : pair μ k = fromBlocks ((Real.cos μ : ℂ) • walk k) ((-Complex.I * Real.sin μ) • walk k) ((-Complex.I * Real.sin μ) • (walk k)ᴴ) ((Real.cos μ : ℂ) • (walk k)ᴴ) := by
  simp [pair, both, bridge, fromBlocks_multiply]

/-- The upper left part of the direction is `−cos μ` times the turn of the massless step. -/
theorem direction_corner (μ : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) : (direction (pair μ k) ω).toBlocks₁₁ = (-(Real.cos μ : ℂ) / Real.sin ω) • turn k := by
  have w : walk k - (walk k)ᴴ = (2 * Complex.I) • turn k := by rw [walk_adjoint, walk]; module
  have e : (direction (pair μ k) ω).toBlocks₁₁ = (Complex.I / (2 * Real.sin ω) * Real.cos μ) • (walk k - (walk k)ᴴ) := by
    rw [direction, pair_blocks, fromBlocks_conjTranspose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, toBlocks_fromBlocks₁₁]
    simp only [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    module
  rw [e, w, smul_smul]
  congr 1
  rw [show Complex.I / (2 * Real.sin ω) * Real.cos μ * (2 * Complex.I) = (Complex.I * Complex.I) * Real.cos μ / Real.sin ω by ring, Complex.I_mul_I]; ring

theorem direction_trace (μ : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) : (direction (pair μ k) ω).trace = 0 := by
  have b (A B C D : ConcreteFermion.Spin) : (fromBlocks A B C D).trace = A.trace + D.trace := by simp [trace, Fintype.sum_sum_type]
  rw [direction, pair_blocks, trace_smul, trace_sub, trace_conjTranspose, b]
  simp only [trace_smul, trace_conjTranspose, smul_eq_mul, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem turn_rest : turn 0 = 0 := by simp [turn, tilt, tilt', five]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- **A change of the links opens a pair.** The matter was at rest, and all links of the axes got the phases `θ`. Then a lower wave of the old step has an upper part in the new one. -/
theorem opens {μ : ℝ} (hs : Real.sin μ ≠ 0) (hc : Real.cos μ ≠ 0) {θ : Fin 3 → ℝ} (hθ : mean θ ^ 2 ≠ 1) {ω : ℝ} (hω : Real.sin ω ≠ 0) (wave : Real.cos ω = Real.cos μ * mean θ) :
    (1 + direction (pair μ θ) ω) * (1 - direction (pair μ 0) μ) ≠ 0 := by
  intro none
  have z : mean 0 = 1 := by simp [mean]; norm_num
  have a : pair μ 0 + (pair μ 0)ᴴ = ((2 * Real.cos μ : ℝ) : ℂ) • 1 := by rw [pair_double, z, mul_one]
  have b : pair μ θ + (pair μ θ)ᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1 := by rw [pair_double, wave]
  have e := joins direction_hermitian direction_hermitian (direction_square hs (pair_unitary μ 0) a) (direction_square hω (pair_unitary μ θ) b) (by rw [direction_trace, direction_trace]) none
  have c := congrArg toBlocks₁₁ e
  rw [direction_corner, direction_corner, turn_rest, smul_zero] at c
  have t : turn θ = 0 := (smul_eq_zero.1 c).resolve_left (div_ne_zero (neg_ne_zero.2 (by exact_mod_cast hc)) (by exact_mod_cast hω))
  have q := turn_square θ
  rw [t, mul_zero] at q
  have r := congrFun (congrFun q 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at r
  have r' : 1 - mean θ ^ 2 = 0 := by exact_mod_cast r.symm
  exact hθ (by linarith)

/-- All parts of the direction. -/
theorem direction_blocks (μ : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) : direction (pair μ k) ω = fromBlocks ((-(Real.cos μ : ℂ) / Real.sin ω) • turn k) ((Real.sin μ / Real.sin ω : ℂ) • walk k) ((Real.sin μ / Real.sin ω : ℂ) • (walk k)ᴴ) ((Real.cos μ / Real.sin ω : ℂ) • turn k) := by
  have w : walk k - (walk k)ᴴ = (2 * Complex.I) • turn k := by rw [walk_adjoint, walk]; module
  have w' : (walk k)ᴴ - walk k = (-(2 * Complex.I)) • turn k := by rw [neg_smul, ← w, neg_sub]
  have i := Complex.I_mul_I
  rw [direction, pair_blocks, fromBlocks_conjTranspose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul]
  simp only [conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  congr 1
  · rw [← sub_eq_add_neg, ← smul_sub, w, smul_smul, smul_smul]; congr 1
    linear_combination (Real.cos μ / Real.sin ω : ℂ) * i
  · rw [← sub_eq_add_neg, ← sub_smul, smul_smul]; congr 1
    linear_combination (-(Real.sin μ : ℂ) / Real.sin ω) * i
  · rw [← sub_eq_add_neg, ← sub_smul, smul_smul]; congr 1
    linear_combination (-(Real.sin μ : ℂ) / Real.sin ω) * i
  · rw [← sub_eq_add_neg, ← smul_sub, w', smul_smul, smul_smul]; congr 1
    linear_combination (-(Real.cos μ : ℂ) / Real.sin ω) * i

/-- The mean chance of the four lower waves at rest to go up, if all links get the phases `θ` in one tick. -/
def chance (μ : ℝ) (θ : Fin 3 → ℝ) (ω : ℝ) : ℂ := ((1 + direction (pair μ θ) ω) * (1 - direction (pair μ 0) μ)).trace / 16

/-- **The chance.** -/
theorem chance_eq {μ : ℝ} (hs : Real.sin μ ≠ 0) (θ : Fin 3 → ℝ) (ω : ℝ) : chance μ θ ω = (((1 - mean θ * Real.sin μ / Real.sin ω) / 2 : ℝ) : ℂ) := by
  have s : (Real.sin μ : ℂ) ≠ 0 := by exact_mod_cast hs
  have b (A B C D : ConcreteFermion.Spin) : (fromBlocks A B C D).trace = A.trace + D.trace := by simp [trace, Fintype.sum_sum_type]
  have z : mean 0 = 1 := by simp [mean]; norm_num
  have w0 : walk 0 = 1 := by rw [walk, turn_rest, z]; simp
  have n0 : direction (pair μ 0) μ = fromBlocks 0 1 1 0 := by rw [direction_blocks, turn_rest, w0, div_self s]; simp
  have t : (walk θ).trace + ((walk θ)ᴴ).trace = 8 * (mean θ : ℂ) := by
    rw [← trace_add, walk_double, trace_smul, trace_one]; simp; ring
  have p : (direction (pair μ θ) ω * direction (pair μ 0) μ).trace = Real.sin μ / Real.sin ω * (8 * mean θ) := by
    rw [n0, direction_blocks, fromBlocks_multiply, b]
    simp only [mul_zero, mul_one, zero_add, add_zero, trace_smul, smul_eq_mul]
    rw [← mul_add, t]
  unfold chance
  simp only [add_mul, mul_sub, mul_one, one_mul, trace_add, trace_sub, p, direction_trace]
  rw [trace_one]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast; ring

/-! ## The state of least phase -/

section filling
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)

/-- The lower waves. -/
def lower : Finset ι := univ.filter fun i => e i < 0

omit [Fintype ι] in
theorem cut (S T : Finset ι) : ∑ i ∈ S, e i = ∑ i ∈ S \ T, e i + ∑ i ∈ S ∩ T, e i := by
  rw [← sum_sdiff (inter_subset_left : S ∩ T ⊆ S), sdiff_inter_self_left]

theorem out_low {S : Finset ι} {i : ι} (h : i ∈ lower e \ S) : e i < 0 := (mem_filter.1 (Finset.mem_sdiff.1 h).1).2

theorem out_up {S : Finset ι} {i : ι} (h : i ∈ S \ lower e) : 0 ≤ e i :=
  not_lt.1 fun k => (Finset.mem_sdiff.1 h).2 (mem_filter.2 ⟨mem_univ i, k⟩)

/-- **To take the lower waves is least.** -/
theorem least_filling (S : Finset ι) : ∑ i ∈ lower e, e i ≤ ∑ i ∈ S, e i := by
  rw [cut e (lower e) S, cut e S (lower e), inter_comm S]
  have a : ∑ i ∈ lower e \ S, e i ≤ 0 := sum_nonpos fun i hi => (out_low e hi).le
  have b : 0 ≤ ∑ i ∈ S \ lower e, e i := sum_nonneg fun i hi => out_up e hi
  linarith

/-- **And it is the only one**, if no wave has the phase zero. -/
theorem only_filling (ne : ∀ i, e i ≠ 0) {S : Finset ι} (h : ∑ i ∈ S, e i = ∑ i ∈ lower e, e i) : S = lower e := by
  rw [cut e (lower e) S, cut e S (lower e), inter_comm S] at h
  have a (i) (hi : i ∈ lower e \ S) : e i < 0 := out_low e hi
  have b (i) (hi : i ∈ S \ lower e) : 0 < e i := lt_of_le_of_ne (out_up e hi) (ne i).symm
  have a' : ∑ i ∈ lower e \ S, e i ≤ 0 := sum_nonpos fun i hi => (a i hi).le
  have b' : 0 ≤ ∑ i ∈ S \ lower e, e i := sum_nonneg fun i hi => (b i hi).le
  refine Subset.antisymm (sdiff_eq_empty_iff_subset.1 ?_) (sdiff_eq_empty_iff_subset.1 ?_)
  · by_contra c
    have := sum_pos b (nonempty_iff_ne_empty.2 c)
    linarith
  · by_contra c
    have := sum_neg a (nonempty_iff_ne_empty.2 c)
    linarith

/-- **It is half of all waves**, so it has no charge if empty and full are opposite. -/
theorem neutral (ne : ∀ i, e i ≠ 0) (opposite : ι ≃ ι) (h : ∀ i, e (opposite i) = -e i) : 2 * (lower e).card = Fintype.card ι := by
  have c : (lower e).card = (lower e)ᶜ.card := by
    refine card_equiv opposite fun i => ?_
    have := ne i
    simp only [lower, mem_filter, mem_univ, true_and, mem_compl, h, not_lt]
    constructor <;> intro k
    · linarith
    · exact lt_of_le_of_ne (by linarith) this
  have := card_add_card_compl (lower e)
  omega
end filling

/-! ## What it costs -/

/-- **At least two rest phases.** -/
theorem pair_least {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < Real.pi / 2) (k k' : Fin 3 → ℝ) : 2 * μ ≤ phase μ k + phase μ k' := by
  have r (k : Fin 3 → ℝ) : μ ≤ phase μ k := by
    have e := pair_rest h0 (by linarith [Real.pi_pos] : μ ≤ Real.pi)
    rcases (mean_le k).1.lt_or_eq with h | h
    · rw [← e]; simpa only [e] using (pair_rises h0 h1 h).le
    · unfold phase; rw [h, mul_one, Real.arccos_cos h0 (by linarith [Real.pi_pos])]
  linarith [r k, r k']

/-- **One wave of light has nothing to spare for a pair.** -/
theorem one_light (μ : ℝ) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = 1 / 3 * size K) : ω ≤ phase μ k + phase μ (k - K) := by
  have even (k : Fin 3 → ℝ) : mean (fun j => -k j) = mean k := by simp [mean]
  have t := angle_le_angle_add_angle (arrow 0) (leaned μ k) (arrow K)
  have a : angle (arrow 0) (arrow K) = ω := by
    simp only [angle, unit_arrow, inner_arrow, mul_one, div_one, Pi.zero_apply, zero_sub, even]
    rw [← (same_cone K ω).1 light, Real.arccos_cos w0 w1]
  have b : angle (arrow 0) (leaned μ k) = phase μ k := by simp only [angle, unit_arrow, unit_leaned, inner_leaned, mul_one, div_one, Pi.zero_apply, zero_sub, even, phase]
  have c : angle (leaned μ k) (arrow K) = phase μ (k - K) := by
    rw [angle_comm]
    simp only [angle, unit_arrow, unit_leaned, inner_leaned, mul_one, div_one, phase]
    rw [← even]; congr 3; funext j; simp
  rwa [a, b, c] at t

/-- **Two waves that meet head on are enough**: each has the phase `μ`, the momenta cancel, and together they have the phase of a pair at rest. -/
theorem two_lights {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ Real.pi) : 4 * Real.sin (μ / 2) ^ 2 = 1 / 3 * size (diagonal μ) ∧ 4 * Real.sin (μ / 2) ^ 2 = 1 / 3 * size (diagonal (-μ)) ∧
    diagonal μ + diagonal (-μ) = 0 ∧ μ + μ = phase μ 0 + phase μ 0 := by
  refine ⟨(same_cone _ _).2 (mean_diagonal μ).symm, (same_cone _ _).2 (by rw [mean_diagonal, Real.cos_neg]), ?_, by rw [pair_rest h0 h1]⟩
  funext j; simp [LightPrice.diagonal]

/-! ## When it is safe -/

/-- **The chance to be undone fades.** -/
theorem undone_tail {p : ℕ → ℝ} {C : ℝ} (pos : ∀ n, 0 ≤ p n) (thin : ∀ n, p n ≤ C * (1 / (n : ℝ) ^ 3)) : Summable p ∧ Tendsto (fun N => ∑' n, p (n + N)) atTop (𝓝 0) :=
  ⟨.of_nonneg_of_le pos thin ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C), tendsto_sum_nat_add p⟩

end E8Transitions.PairBirth
