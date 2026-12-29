import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-!
# When does an amplitude last?

A record can be an amplitude on infinitely many configurations, and the tick keeps its norm and all angles. Then no distinction is lost. But the amplitude can still run away over the configurations. This module says in four ways when it does not. `U` is the tick, `b` are the configurations. No price is used here.

* **`Held`**: for each error there is one finite store that is enough at all ticks. This is Capacity (a finite store) at each Margin (the error).
* `held_iff_compact`: the same as a history with a compact closure.
* `held_iff_returns`: **the same as coming back**, as near as one wants, with a longest wait for each error. This form names no store and no price. It is Map: what the record was can be had again by waiting.
* `held_iff_still`: **the same as being made of states that only turn their phase.** In the usual words: the state lies in the part of `U` with a pure point spectrum.
* `held_iff_rooms`: the same as fitting, up to each error, a finite room that the tick itself keeps. **This is the store that pays.** It need not be read from the configurations (`RecordBounds.mirror`).

**One share for all is enough** (`all_partly_iff`). `Partly`: some share, how small it may be, stays in some finite store at all ticks. If **each** state has this, then each state is held, for each error. So if PM asks for a finite store with any fixed tolerance, and asks it of each state, the size of the tolerance does not matter. For **one** state it does (`RecordBounds.partly_not_held`).

**How it is proved.** `meanOp` is the mean over all ticks of the projection on the state. It is a limit along an ultrafilter. Its trace is at most one, so it is compact (`meanOp_compact`), and it goes with the tick (`meanOp_step`). If a share stays in a finite store it is not zero. So one of its values has a finite room that the tick keeps, and there the tick has a state that only turns its phase (`partly_meets`).

**What PM says and what not.** That a record is an amplitude, and that a store may have an error, are readings. PM has both kinds of Capacity: `Requirements.PMRequirements.finiteness` says that each budget holds finitely many states, and not that one budget holds the history. `PillarNecessity.Model` has one bound for a real record. See `RecordBounds` for the list.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace Classical
namespace PersistenceMechanics.CoherentRecord

variable {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis S ℂ H)

/-! ## A finite store -/

/-- The share of a state in finitely many configurations. -/
def share (F : Finset S) (x : H) : ℝ := ∑ s ∈ F, ‖⟪b s, x⟫_ℂ‖ ^ 2

/-- What the store `F` keeps of a state. -/
def cut (F : Finset S) (x : H) : H := ∑ s ∈ F, ⟪b s, x⟫_ℂ • b s

theorem weights (x : H) : HasSum (fun s => ‖⟪b s, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert h using 1
  · funext s
    rw [← inner_conj_symm x (b s), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self]
    simp
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem share_le (F : Finset S) (x : H) : share b F x ≤ ‖x‖ ^ 2 := sum_le_hasSum F (fun _ _ => sq_nonneg _) (weights b x)

theorem share_mono {F G : Finset S} (h : F ⊆ G) (x : H) : share b F x ≤ share b G x := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem inner_cut (F : Finset S) (x : H) (s : S) : ⟪b s, cut b F x⟫_ℂ = if s ∈ F then ⟪b s, x⟫_ℂ else 0 := by
  simp [cut, inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]

/-- **What is lost is the share outside.** -/
theorem lost (F : Finset S) (x : H) : ‖x - cut b F x‖ ^ 2 = ‖x‖ ^ 2 - share b F x := by
  have h1 := weights b (x - cut b F x)
  have h2 := (weights b x).sub (hasSum_sum_of_ne_finset_zero (s := F) (f := fun s => if s ∈ F then ‖⟪b s, x⟫_ℂ‖ ^ 2 else 0) fun s hs => by simp [hs])
  have e : ∑ s ∈ F, (if s ∈ F then ‖⟪b s, x⟫_ℂ‖ ^ 2 else 0) = share b F x := sum_congr rfl fun s hs => by simp [hs]
  rw [e] at h2
  refine h1.unique ?_
  convert h2 using 1
  funext s
  rw [inner_sub_right, inner_cut]
  split_ifs <;> simp

theorem cut_add (F : Finset S) (x y : H) : cut b F (x + y) = cut b F x + cut b F y := by simp [cut, inner_add_right, add_smul, sum_add_distrib]

theorem cut_smul (F : Finset S) (z : ℂ) (x : H) : cut b F (z • x) = z • cut b F x := by simp [cut, inner_smul_right, mul_smul, smul_sum]

theorem lost_mono {F G : Finset S} (h : F ⊆ G) (x : H) : ‖x - cut b G x‖ ≤ ‖x - cut b F x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lost, lost]; linarith [share_mono b h x]

theorem lost_le (F : Finset S) (x : H) : ‖x - cut b F x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lost]; linarith [sum_nonneg fun s (_ : s ∈ F) => sq_nonneg ‖⟪b s, x⟫_ℂ‖, show share b F x = ∑ s ∈ F, ‖⟪b s, x⟫_ℂ‖ ^ 2 from rfl]

/-- Each state fits a finite store up to any error. -/
theorem fits (x : H) {ε : ℝ} (hε : 0 < ε) : ∃ F, ‖x - cut b F x‖ < ε := by
  obtain ⟨F, hF⟩ := ((weights b x).eventually (lt_mem_nhds (show ‖x‖ ^ 2 - ε ^ 2 < ‖x‖ ^ 2 by nlinarith [sq_pos_of_pos hε]))).exists
  refine ⟨F, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [lost]; unfold share; linarith

/-! ## One history -/

variable (U : H ≃ₗᵢ[ℂ] H)

/-- The state after `n` ticks. -/
def after (n : ℕ) (x : H) : H := (U^[n]) x

theorem after_succ (n : ℕ) (x : H) : after U (n + 1) x = U (after U n x) := Function.iterate_succ_apply' _ _ _

theorem after_add (m n : ℕ) (x : H) : after U (m + n) x = after U m (after U n x) := Function.iterate_add_apply _ _ _ _

theorem after_dist (n : ℕ) (x y : H) : ‖after U n x - after U n y‖ = ‖x - y‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ, after_succ, ← map_sub, U.norm_map, ih]

theorem after_norm (n : ℕ) (x : H) : ‖after U n x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ, U.norm_map, ih]

theorem after_plus (n : ℕ) (x y : H) : after U n (x + y) = after U n x + after U n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ, after_succ, after_succ, ih, map_add]

theorem after_smul (n : ℕ) (z : ℂ) (x : H) : after U n (z • x) = z • after U n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ, after_succ, ih, map_smul]

/-- **Held:** for each error there is one finite store that is enough at all ticks. -/
def Held (x : H) : Prop := ∀ ε > 0, ∃ F : Finset S, ∀ n, ‖after U n x - cut b F (after U n x)‖ < ε

/-- **Partly held:** some share stays in one finite store at all ticks. -/
def Partly (x : H) : Prop := ∃ δ > 0, ∃ F : Finset S, ∀ n, δ ≤ share b F (after U n x)

/-- **Comes back:** for each error there is a longest wait. -/
def Returns (x : H) : Prop := ∀ ε > 0, ∃ L : ℕ, ∀ m, ∃ n ≤ L, ‖after U (m + n) x - x‖ < ε

theorem Held.add {x y : H} (hx : Held b U x) (hy : Held b U y) : Held b U (x + y) := by
  intro ε hε
  obtain ⟨F, hF⟩ := hx (ε / 2) (by linarith)
  obtain ⟨G, hG⟩ := hy (ε / 2) (by linarith)
  refine ⟨F ∪ G, fun n => ?_⟩
  rw [after_plus, cut_add, add_sub_add_comm]
  have a := (lost_mono b (subset_union_left (s₁ := F) (s₂ := G)) (after U n x)).trans_lt (hF n)
  have c := (lost_mono b (subset_union_right (s₁ := F) (s₂ := G)) (after U n y)).trans_lt (hG n)
  linarith [norm_add_le (after U n x - cut b (F ∪ G) (after U n x)) (after U n y - cut b (F ∪ G) (after U n y))]

theorem Held.smul {x : H} (z : ℂ) (hx : Held b U x) : Held b U (z • x) := by
  intro ε hε
  obtain ⟨F, hF⟩ := hx (ε / (‖z‖ + 1)) (by positivity)
  refine ⟨F, fun n => ?_⟩
  rw [after_smul, cut_smul, ← smul_sub, norm_smul]
  have h := hF n
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [norm_nonneg (after U n x - cut b F (after U n x))]

/-- The held states are closed under limits. -/
theorem held_limit {x : H} (h : ∀ ε > 0, ∃ y, Held b U y ∧ ‖x - y‖ < ε) : Held b U x := by
  intro ε hε
  obtain ⟨y, hy, d⟩ := h (ε / 2) (by linarith)
  obtain ⟨F, hF⟩ := hy (ε / 2) (by linarith)
  refine ⟨F, fun n => ?_⟩
  have e : after U n x = after U n y + after U n (x - y) := by rw [← after_plus, add_sub_cancel]
  rw [e, cut_add, add_sub_add_comm]
  have a := lost_le b F (after U n (x - y))
  rw [after_norm] at a
  linarith [norm_add_le (after U n y - cut b F (after U n y)) (after U n (x - y) - cut b F (after U n (x - y))), hF n]

/-- A state that only turns its phase is held. -/
theorem turns_held {v : H} {l : ℂ} (h : U v = l • v) : Held b U v := by
  intro ε hε
  obtain ⟨F, hF⟩ := fits b v hε
  have e (n : ℕ) : ∃ z : ℂ, after U n v = z • v := by
    induction n with
    | zero => exact ⟨1, by simp [after]⟩
    | succ n ih => obtain ⟨z, hz⟩ := ih; exact ⟨z * l, by rw [after_succ, hz, map_smul, h, smul_smul]⟩
  refine ⟨F, fun n => ?_⟩
  obtain ⟨z, hz⟩ := e n
  have nz : ‖z‖ * ‖v‖ = ‖v‖ := by rw [← norm_smul, ← hz, after_norm]
  rw [hz, cut_smul, ← smul_sub, norm_smul]
  by_cases v0 : v = 0
  · subst v0; simpa [cut] using hε
  · have : ‖z‖ = 1 := by have := norm_ne_zero_iff.2 v0; exact mul_right_cancel₀ this (by rw [nz, one_mul])
    rw [this, one_mul]; exact hF

/-! ### Held, compact, and coming back -/

theorem cut_bounded (F : Finset S) : LipschitzWith 1 (cut b F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← neg_sub y x]
  have e : cut b F x - cut b F y = cut b F (x - y) := by rw [sub_eq_add_neg x y, ← neg_one_smul ℂ y, cut_add, cut_smul, neg_one_smul, sub_eq_add_neg]
  rw [e, norm_neg, ← norm_neg (y - x), neg_sub]
  have h := lost b F (x - y)
  have c : ‖cut b F (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have := weights b (cut b F (x - y))
    refine le_of_eq_of_le (this.unique ?_ : _ = share b F (x - y)) (share_le b F _)
    have k := hasSum_sum_of_ne_finset_zero (s := F) (f := fun s => if s ∈ F then ‖⟪b s, x - y⟫_ℂ‖ ^ 2 else 0) (L := SummationFilter.unconditional S) fun s hs => by simp [hs]
    convert k using 1
    · funext s; rw [inner_cut]; split_ifs <;> simp
    · exact sum_congr rfl fun s hs => by simp [hs]
  exact le_of_sq_le_sq c (norm_nonneg _)

/-- **Held is the same as a compact history.** -/
theorem held_iff_compact (x : H) : Held b U x ↔ TotallyBounded (Set.range fun n => after U n x) := by
  constructor
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨F, hF⟩ := h (ε / 2) (by linarith)
    let W : Submodule ℂ H := Submodule.span ℂ (b '' (F : Set S))
    have fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image _)
    have inW (n : ℕ) : cut b F (after U n x) ∈ W := Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
    have small (n : ℕ) : ‖cut b F (after U n x)‖ ≤ ‖x‖ := by
      have := (cut_bounded b F).dist_le_mul (after U n x) 0
      have z : cut b F (0 : H) = 0 := by simp [cut]
      rw [z, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul, after_norm] at this
      exact this
    have tb : TotallyBounded (Metric.closedBall (0 : W) ‖x‖) := (isCompact_closedBall _ _).totallyBounded
    obtain ⟨t, tf, ht⟩ := Metric.totallyBounded_iff.1 tb (ε / 2) (by linarith)
    refine ⟨Subtype.val '' t, tf.image _, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := ht (show (⟨cut b F (after U n x), inW n⟩ : W) ∈ Metric.closedBall (0 : W) ‖x‖ by simpa using small n)
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this ⊢
    obtain ⟨y, hy, d⟩ := this
    refine ⟨y, ⟨y, hy, rfl⟩, ?_⟩
    have d' : dist (cut b F (after U n x)) (y : H) < ε / 2 := d
    have a := hF n
    rw [← dist_eq_norm] at a
    linarith [dist_triangle (after U n x) (cut b F (after U n x)) y]
  · intro h ε hε
    obtain ⟨t, tf, ht⟩ := Metric.totallyBounded_iff.1 h (ε / 2) (by linarith)
    choose G hG using fun y : H => fits b y (show 0 < ε / 2 by linarith)
    refine ⟨tf.toFinset.biUnion G, fun n => ?_⟩
    have := ht ⟨n, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this
    obtain ⟨y, hy, d⟩ := this
    have sub : G y ⊆ tf.toFinset.biUnion G := subset_biUnion_of_mem G (tf.mem_toFinset.2 hy)
    have a := (lost_mono b sub y).trans_lt (hG y)
    set F := tf.toFinset.biUnion G
    have e : after U n x = y + (after U n x - y) := by abel
    rw [e, cut_add, add_sub_add_comm]
    have c := lost_le b F (after U n x - y)
    rw [dist_eq_norm] at d
    linarith [norm_add_le (y - cut b F y) (after U n x - y - cut b F (after U n x - y))]

/-- **Held is the same as coming back**, as near as one wants, with a longest wait for each error. No store and no price is named in this form. -/
theorem held_iff_returns (x : H) : Held b U x ↔ Returns U x := by
  rw [held_iff_compact]
  constructor
  · intro h ε hε
    obtain ⟨t, tf, ht⟩ := Metric.totallyBounded_iff.1 h (ε / 2) (by linarith)
    -- one tick for each ball that is met
    let k : H → ℕ := fun y => if q : ∃ n, dist (after U n x) y < ε / 2 then q.choose else 0
    have hk (y : H) (q : ∃ n, dist (after U n x) y < ε / 2) : dist (after U (k y) x) y < ε / 2 := by simp only [k, q, dite_true]; exact q.choose_spec
    refine ⟨tf.toFinset.sup k, fun m => ?_⟩
    set K := tf.toFinset.sup k
    have := ht ⟨m + K, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this
    obtain ⟨y, hy, d⟩ := this
    have le : k y ≤ K := le_sup (f := k) (tf.mem_toFinset.2 hy)
    refine ⟨K - k y, Nat.sub_le _ _, ?_⟩
    have e : after U (m + K) x = after U (k y) (after U (m + (K - k y)) x) := by rw [← after_add]; congr 1; omega
    have d2 := hk y ⟨_, d⟩
    rw [← after_dist U (k y), ← e, ← dist_eq_norm]
    linarith [dist_triangle_right (after U (m + K) x) (after U (k y) x) y]
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨L, hL⟩ := h ε hε
    let back : ℕ → H := fun n => (U.symm^[n]) x
    have hb (n : ℕ) : after U n (back n) = x := Function.LeftInverse.iterate (fun y => U.apply_symm_apply y) n x
    refine ⟨back '' (Set.Iic L), (Set.finite_Iic L).image _, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨n, hn, d⟩ := hL m
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
    refine ⟨back n, ⟨n, hn, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← after_dist U n, hb, ← after_add, add_comm n m]; exact d

/-! ## What is never quite lost has a state that only turns its phase -/

section core
variable [CompleteSpace H]

/-- The mean of `⟪x, ψₙ⟫⟪ψₙ, y⟫` over the first ticks. -/
def avg (ψ : H) (N : ℕ) (x y : H) : ℂ := (∑ n ∈ range (N + 1), ⟪x, after U n ψ⟫_ℂ * ⟪after U n ψ, y⟫_ℂ) / (N + 1 : ℕ)

omit [CompleteSpace H] in
theorem avg_bound (ψ : H) (N : ℕ) (x y : H) : ‖avg U ψ N x y‖ ≤ ‖ψ‖ ^ 2 * ‖x‖ * ‖y‖ := by
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => (?_ : _ ≤ ‖ψ‖ ^ 2 * ‖x‖ * ‖y‖)).trans (by simp; ring_nf; rfl))
  rw [norm_mul]
  have a := norm_inner_le_norm (𝕜 := ℂ) x (after U n ψ)
  have c := norm_inner_le_norm (𝕜 := ℂ) (after U n ψ) y
  rw [after_norm] at a c
  calc _ ≤ (‖x‖ * ‖ψ‖) * (‖ψ‖ * ‖y‖) := mul_le_mul a c (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem lim_exists (ψ x y : H) : ∃ z, Tendsto (fun N => avg U ψ N x y) (hyperfilter ℕ : Filter ℕ) (𝓝 z) := by
  have c : IsCompact (Metric.closedBall (0 : ℂ) (‖ψ‖ ^ 2 * ‖x‖ * ‖y‖)) := isCompact_closedBall _ _
  obtain ⟨z, -, hz⟩ := c.ultrafilter_le_nhds ((hyperfilter ℕ).map fun N => avg U ψ N x y) (by
    rw [le_principal_iff]
    exact (show ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), avg U ψ N x y ∈ Metric.closedBall (0 : ℂ) (‖ψ‖ ^ 2 * ‖x‖ * ‖y‖) from Filter.Eventually.of_forall fun N => by simpa using avg_bound U ψ N x y))
  exact ⟨z, hz⟩

/-- A mean over all ticks. -/
def lim (ψ x y : H) : ℂ := (lim_exists U ψ x y).choose

omit [CompleteSpace H] in
theorem lim_spec (ψ x y : H) : Tendsto (fun N => avg U ψ N x y) (hyperfilter ℕ : Filter ℕ) (𝓝 (lim U ψ x y)) := (lim_exists U ψ x y).choose_spec

omit [CompleteSpace H] in
theorem lim_unique {ψ x y : H} {z : ℂ} (h : Tendsto (fun N => avg U ψ N x y) (hyperfilter ℕ : Filter ℕ) (𝓝 z)) : lim U ψ x y = z := tendsto_nhds_unique (lim_spec U ψ x y) h

/-- The operator of this mean. -/
def meanOp (ψ : H) : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin (LinearMap.mkContinuous₂ (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (lim U ψ)
    (fun x x' y => lim_unique U (by simpa only [avg, inner_add_left, add_mul, sum_add_distrib, add_div] using (lim_spec U ψ x y).add (lim_spec U ψ x' y)))
    (fun c x y => lim_unique U (by simpa only [avg, inner_smul_left, mul_assoc, ← mul_sum, mul_div_assoc, smul_eq_mul] using (lim_spec U ψ x y).const_mul (starRingEnd ℂ c)))
    (fun x y y' => lim_unique U (by simpa only [avg, inner_add_right, mul_add, sum_add_distrib, add_div] using (lim_spec U ψ x y).add (lim_spec U ψ x y')))
    (fun c x y => lim_unique U (by simpa only [avg, inner_smul_right, mul_left_comm _ c, ← mul_sum, mul_div_assoc, smul_eq_mul, RingHom.id_apply] using (lim_spec U ψ x y).const_mul c)))
  (‖ψ‖ ^ 2) fun x y => le_of_tendsto (lim_spec U ψ x y).norm (Filter.Eventually.of_forall fun N => avg_bound U ψ N x y))

theorem meanOp_inner (ψ x y : H) : ⟪meanOp U ψ x, y⟫_ℂ = lim U ψ x y := by
  rw [meanOp, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl

omit [CompleteSpace H] in
theorem avg_conj (ψ : H) (N : ℕ) (x y : H) : avg U ψ N y x = starRingEnd ℂ (avg U ψ N x y) := by
  simp only [avg, map_div₀, map_sum, map_mul, inner_conj_symm, map_natCast]
  congr 1
  exact sum_congr rfl fun n _ => mul_comm _ _

omit [CompleteSpace H] in
theorem lim_conj (ψ x y : H) : lim U ψ y x = starRingEnd ℂ (lim U ψ x y) :=
  lim_unique U (((Complex.continuous_conj.tendsto _).comp (lim_spec U ψ x y)).congr fun N => (avg_conj U ψ N x y).symm)

theorem meanOp_symm (ψ : H) : (meanOp U ψ : H →ₗ[ℂ] H).IsSymmetric := fun x y => by
  change ⟪meanOp U ψ x, y⟫_ℂ = ⟪x, meanOp U ψ y⟫_ℂ
  rw [← inner_conj_symm x, meanOp_inner, meanOp_inner, ← lim_conj]

omit [CompleteSpace H] in
/-- The mean of the shares of `x`. -/
theorem avg_self (ψ : H) (N : ℕ) (x : H) : avg U ψ N x x = (((∑ n ∈ range (N + 1), ‖⟪x, after U n ψ⟫_ℂ‖ ^ 2) / (N + 1 : ℕ) : ℝ) : ℂ) := by
  rw [avg]; push_cast
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← inner_conj_symm (after U n ψ) x, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

omit [CompleteSpace H] in
theorem lim_self (ψ x : H) : Tendsto (fun N => (∑ n ∈ range (N + 1), ‖⟪x, after U n ψ⟫_ℂ‖ ^ 2) / (N + 1 : ℕ)) (hyperfilter ℕ : Filter ℕ) (𝓝 (lim U ψ x x).re) := by
  have := (Complex.continuous_re.tendsto _).comp (lim_spec U ψ x x)
  refine this.congr fun N => ?_
  rw [Function.comp, avg_self, Complex.ofReal_re]

omit [CompleteSpace H] in
theorem lim_schwarz (ψ x y : H) : ‖lim U ψ x y‖ ^ 2 ≤ (lim U ψ x x).re * (lim U ψ y y).re := by
  refine le_of_tendsto_of_tendsto ((lim_spec U ψ x y).norm.pow 2) ((lim_self U ψ x).mul (lim_self U ψ y)) (Filter.Eventually.of_forall fun N => ?_)
  change ‖avg U ψ N x y‖ ^ 2 ≤ (∑ n ∈ range (N + 1), ‖⟪x, after U n ψ⟫_ℂ‖ ^ 2) / (N + 1 : ℕ) * ((∑ n ∈ range (N + 1), ‖⟪y, after U n ψ⟫_ℂ‖ ^ 2) / (N + 1 : ℕ))
  rw [avg, norm_div, Complex.norm_natCast, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have a : ‖∑ n ∈ range (N + 1), ⟪x, after U n ψ⟫_ℂ * ⟪after U n ψ, y⟫_ℂ‖ ≤ ∑ n ∈ range (N + 1), ‖⟪x, after U n ψ⟫_ℂ‖ * ‖⟪y, after U n ψ⟫_ℂ‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => by rw [norm_mul, norm_inner_symm (after U n ψ) y]))
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

omit [CompleteSpace H] in
/-- The mean goes with the tick. -/
theorem lim_step (ψ x y : H) : lim U ψ (U x) (U y) = lim U ψ x y := by
  refine lim_unique U ?_
  have k (N : ℕ) : avg U ψ N (U x) (U y) = avg U ψ N x y + (⟪U x, ψ⟫_ℂ * ⟪ψ, U y⟫_ℂ - ⟪x, after U N ψ⟫_ℂ * ⟪after U N ψ, y⟫_ℂ) / (N + 1 : ℕ) := by
    rw [avg, avg, ← add_div]
    congr 1
    rw [sum_range_succ', sum_range_succ (fun n => ⟪x, after U n ψ⟫_ℂ * ⟪after U n ψ, y⟫_ℂ)]
    simp only [after_succ, U.inner_map_map]
    change _ + ⟪U x, ψ⟫_ℂ * ⟪ψ, U y⟫_ℂ = _
    ring
  have z : Tendsto (fun N : ℕ => (⟪U x, ψ⟫_ℂ * ⟪ψ, U y⟫_ℂ - ⟪x, after U N ψ⟫_ℂ * ⟪after U N ψ, y⟫_ℂ) / (N + 1 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => (‖⟪U x, ψ⟫_ℂ * ⟪ψ, U y⟫_ℂ‖ + ‖x‖ * ‖ψ‖ * (‖ψ‖ * ‖y‖)) * (1 / ((N : ℝ) + 1))) (fun N => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _)
    rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
    push_cast
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) (by positivity)
    rw [norm_mul]
    have a := norm_inner_le_norm (𝕜 := ℂ) x (after U N ψ)
    have c := norm_inner_le_norm (𝕜 := ℂ) (after U N ψ) y
    rw [after_norm] at a c
    exact mul_le_mul a c (norm_nonneg _) (by positivity)
  have := (lim_spec U ψ x y).add (z.mono_left Nat.hyperfilter_le_atTop)
  rw [add_zero] at this
  exact this.congr fun N => (k N).symm

theorem meanOp_step (ψ x : H) : meanOp U ψ (U x) = U (meanOp U ψ x) := by
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨y, rfl⟩ := U.surjective y
  rw [U.inner_map_map, meanOp_inner, meanOp_inner, lim_step]

omit [CompleteSpace H] in
/-- Orthonormal directions share at most the whole. -/
theorem trace_le (ψ : H) (E : Finset H) (hE : Orthonormal ℂ (Subtype.val : E → H)) : ∑ e ∈ E, (lim U ψ e e).re ≤ ‖ψ‖ ^ 2 := by
  refine le_of_tendsto (tendsto_finsetSum E fun e _ => lim_self U ψ e) (Filter.Eventually.of_forall fun N => ?_)
  rw [← sum_div, div_le_iff₀ (by positivity), sum_comm]
  refine (sum_le_sum fun n _ => (?_ : _ ≤ ‖ψ‖ ^ 2)).trans (by simp; ring_nf; rfl)
  have := hE.sum_inner_products_le (after U n ψ) (s := univ)
  rw [after_norm] at this
  rwa [← sum_coe_sort]

omit [CompleteSpace H] in
theorem lim_nonneg (ψ x : H) : 0 ≤ (lim U ψ x x).re := ge_of_tendsto (lim_self U ψ x) (Filter.Eventually.of_forall fun N => by positivity)

/-- **The mean over all ticks is a compact operator.** -/
theorem meanOp_compact (ψ : H) : IsCompactOperator (meanOp U ψ) := by
  let T : Set ℝ := {r | ∃ E : Finset H, Orthonormal ℂ (Subtype.val : E → H) ∧ r = ∑ e ∈ E, (lim U ψ e e).re}
  have ne : T.Nonempty := ⟨0, ∅, by simp [Orthonormal], by simp⟩
  have bd : BddAbove T := ⟨‖ψ‖ ^ 2, by rintro _ ⟨E, hE, rfl⟩; exact trace_le U ψ E hE⟩
  have near (k : ℕ) : ∃ E : Finset H, Orthonormal ℂ (Subtype.val : E → H) ∧ sSup T - 1 / ((k : ℝ) + 1) < ∑ e ∈ E, (lim U ψ e e).re := by
    obtain ⟨_, ⟨E, hE, rfl⟩, h⟩ := exists_lt_of_lt_csSup ne (show sSup T - 1 / ((k : ℝ) + 1) < sSup T by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨E, hE, h⟩
  choose E on hE using near
  -- outside `E k` the mean is small
  have small (k : ℕ) (x : H) (hx : ∀ e ∈ E k, ⟪e, x⟫_ℂ = 0) : (lim U ψ x x).re ≤ 1 / ((k : ℝ) + 1) * ‖x‖ ^ 2 := by
    by_cases x0 : x = 0
    · subst x0
      have : lim U ψ 0 0 = 0 := lim_unique U (by simp [avg])
      rw [this]; simp
    have nx : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 x0
    set u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hu
    have u1 : ‖u‖ = 1 := by rw [hu, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ nx.ne']
    have uE : ∀ e ∈ E k, ⟪e, u⟫_ℂ = 0 := fun e he => by rw [hu, inner_smul_right, hx e he, mul_zero]
    have un : u ∉ E k := fun h => by
      have := uE u h
      rw [inner_self_eq_zero] at this
      rw [this, norm_zero] at u1; exact zero_ne_one u1
    have on' : Orthonormal ℂ (Subtype.val : (insert u (E k) : Finset H) → H) := by
      have o := orthonormal_subtype_iff_ite.1 (on k)
      refine orthonormal_subtype_iff_ite.2 fun v hv w hw => ?_
      rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hw with rfl | hw
      · rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, u1]; simp
      · rw [ite_eq_right (fun h => un (by rw [h]; exact hw)), ← inner_conj_symm, uE w hw, map_zero]
      · rw [ite_eq_right (fun h => un (by rw [← h]; exact hv)), uE v hv]
      · exact o v hv w hw
    have le := le_csSup bd ⟨_, on', rfl⟩
    rw [sum_insert un] at le
    have lu : (lim U ψ x x).re = ‖x‖ ^ 2 * (lim U ψ u u).re := by
      have e : x = ((‖x‖ : ℝ) : ℂ) • u := by rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ nx.ne', Complex.ofReal_one, one_smul]
      have : lim U ψ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) * lim U ψ u u := by
        rw [← meanOp_inner, ← meanOp_inner]
        conv_lhs => rw [e]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [lu]
    nlinarith [hE k, sq_nonneg ‖x‖]
  let W (k : ℕ) : Submodule ℂ H := Submodule.span ℂ (E k : Set H)
  have fd (k : ℕ) : FiniteDimensional ℂ (W k) := FiniteDimensional.span_finset ℂ (E k)
  let Q (k : ℕ) : H →L[ℂ] H := (meanOp U ψ).comp (W k).starProjection
  have cQ (k : ℕ) : IsCompactOperator (Q k) := by
    have c1 : IsCompactOperator (id : W k → W k) := isCompactOperator_id_iff_finiteDimensional.2 (fd k)
    have c2 := (c1.comp_clm (W k).orthogonalProjectionOnto).clm_comp ((meanOp U ψ).comp (W k).subtypeL)
    exact c2
  have lim0 : Tendsto Q atTop (𝓝 (meanOp U ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have bnd (k : ℕ) : ‖Q k - meanOp U ψ‖ ≤ √(1 / ((k : ℝ) + 1) * ‖ψ‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      set z := x - (W k).starProjection x with hz
      have e : (Q k - meanOp U ψ) x = -meanOp U ψ z := by simp [Q, hz]
      rw [e, norm_neg]
      have hz0 : ∀ e ∈ E k, ⟪e, z⟫_ℂ = 0 := fun e he => (Submodule.mem_orthogonal _ _).1 ((W k).sub_starProjection_mem_orthogonal x) e (Submodule.subset_span he)
      have zx : ‖z‖ ≤ ‖x‖ := by
        have := (W k).norm_sq_eq_add_norm_sq_starProjection x
        have w : ‖(W k)ᗮ.starProjection x‖ = ‖z‖ := by rw [hz, Submodule.starProjection_orthogonal_val]
        rw [w] at this
        exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(W k).starProjection x‖]) (norm_nonneg _)
      set y := meanOp U ψ z with hy
      have s1 := lim_schwarz U ψ z y
      have s2 : ‖lim U ψ z y‖ = ‖y‖ ^ 2 := by
        rw [← meanOp_inner, ← hy, inner_self_eq_norm_sq_to_K]; simp
      have s3 : (lim U ψ y y).re ≤ ‖ψ‖ ^ 2 * ‖y‖ ^ 2 := by
        refine (Complex.re_le_norm _).trans ((le_of_tendsto (lim_spec U ψ y y).norm (Filter.Eventually.of_forall fun N => avg_bound U ψ N y y)).trans (le_of_eq (by ring)))
      have s4 := small k z hz0
      rw [s2] at s1
      have s5 : ‖y‖ ^ 2 ≤ 1 / ((k : ℝ) + 1) * ‖ψ‖ ^ 2 * ‖z‖ ^ 2 := by
        by_cases y0 : ‖y‖ ^ 2 = 0
        · rw [y0]; positivity
        have p : 0 < ‖y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm y0)
        have := s1.trans (mul_le_mul s4 s3 (lim_nonneg U ψ y) (by positivity))
        refine le_of_mul_le_mul_right ?_ p
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (s5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact pow_le_pow_left₀ (norm_nonneg _) zx 2
    refine squeeze_zero (fun _ => norm_nonneg _) bnd ?_
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖ψ‖ ^ 2)).sqrt
    simpa using this
  exact isCompactOperator_of_tendsto lim0 (Filter.Eventually.of_forall cQ)

/-- **A state of which some share stays in a finite store is not at right angles to all states that only turn their phase.** -/
theorem partly_meets {ψ : H} (h : Partly b U ψ) : ∃ (v : H) (l : ℂ), U v = l • v ∧ ⟪v, ψ⟫_ℂ ≠ 0 := by
  by_contra no
  push Not at no
  obtain ⟨δ, hδ, F, hF⟩ := h
  -- the mean operator is not zero
  have pos : δ ≤ ∑ s ∈ F, (lim U ψ (b s) (b s)).re := by
    refine ge_of_tendsto (tendsto_finsetSum F fun s _ => lim_self U ψ (b s)) (Filter.Eventually.of_forall fun N => ?_)
    rw [← sum_div, le_div_iff₀ (by positivity), sum_comm]
    have : ∑ _n ∈ range (N + 1), δ ≤ ∑ n ∈ range (N + 1), ∑ s ∈ F, ‖⟪b s, after U n ψ⟫_ℂ‖ ^ 2 := sum_le_sum fun n _ => hF n
    simpa [mul_comm] using this
  have K0 : meanOp U ψ ≠ 0 := fun z => by
    have : ∀ x, lim U ψ x x = 0 := fun x => by rw [← meanOp_inner, z]; simp
    simp only [this, Complex.zero_re, sum_const_zero] at pos
    linarith
  -- so it has a value that is not zero
  have full := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (meanOp_compact U ψ) (meanOp_symm U ψ)
  obtain ⟨μ, μ0, x, hx, x0⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ ∃ x, meanOp U ψ x = μ • x ∧ x ≠ 0 := by
    by_contra q
    push Not at q
    refine K0 (ContinuousLinearMap.ext fun y => ?_)
    have : meanOp U ψ y ∈ (⨆ μ, Module.End.eigenspace (meanOp U ψ : H →ₗ[ℂ] H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.iSup_induction _ (motive := fun z => ⟪z, meanOp U ψ y⟫_ℂ = 0) hz (fun μ z hz => ?_) (by simp) fun a c ha hc => by rw [inner_add_left, ha, hc, add_zero]
      have hz' : meanOp U ψ z = μ • z := Module.End.mem_eigenspace_iff.1 hz
      have s : ⟪meanOp U ψ z, y⟫_ℂ = ⟪z, meanOp U ψ y⟫_ℂ := meanOp_symm U ψ z y
      rw [← s, hz']
      by_cases m : μ = 0
      · simp [m]
      · rw [q μ m z hz']; simp
    rw [full] at this
    simpa using this
  -- its states with this value make a finite room that the tick keeps
  let V := Module.End.eigenspace (meanOp U ψ : H →ₗ[ℂ] H) μ
  have fd : FiniteDimensional ℂ V := by
    have map : ∀ v ∈ V, (meanOp U ψ : H →ₗ[ℂ] H) v ∈ V := fun v hv => by rw [Module.End.mem_eigenspace_iff.1 hv]; exact V.smul_mem _ hv
    have cl : IsClosed (V : Set H) := by
      have e : (V : Set H) = {v | meanOp U ψ v = μ • v} := by ext v; exact Module.End.mem_eigenspace_iff
      rw [e]; exact isClosed_eq (meanOp U ψ).continuous (continuous_const_smul μ)
    have c := (IsCompactOperator.restrict (meanOp_compact U ψ) map cl).smul μ⁻¹
    refine FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) ?_
    convert c using 1
    funext v
    refine Subtype.ext ?_
    change (v : H) = μ⁻¹ • meanOp U ψ v
    rw [show meanOp U ψ v = μ • (v : H) from Module.End.mem_eigenspace_iff.1 v.2, smul_smul, inv_mul_cancel₀ μ0, one_smul]
  have keep : ∀ v ∈ V, U v ∈ V := fun v hv => by
    have hv' : meanOp U ψ v = μ • v := Module.End.mem_eigenspace_iff.1 hv
    refine Module.End.mem_eigenspace_iff.2 ?_
    change meanOp U ψ (U v) = μ • U v
    rw [meanOp_step, hv', map_smul]
  have nt : Nontrivial V := ⟨⟨⟨x, Module.End.mem_eigenspace_iff.2 hx⟩, 0, fun h => x0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((U.toLinearEquiv : H →ₗ[ℂ] H).restrict keep)
  obtain ⟨⟨v, hv⟩, hv1⟩ := hl.exists_hasEigenvector
  have e1 : U v = l • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv1.1)
  have v0 : v ≠ 0 := fun h => hv1.2 (Subtype.ext h)
  have an (n : ℕ) : ⟪v, after U n ψ⟫_ℂ = 0 := by
    have l0 : l ≠ 0 := fun h => v0 (U.injective (by rw [e1, h, zero_smul, map_zero]))
    induction n with
    | zero => exact no v l e1
    | succ n ih =>
      have := U.inner_map_map v (after U n ψ)
      rw [ih, e1, inner_smul_left] at this
      rw [after_succ]
      exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 l0)
  have z : lim U ψ v v = 0 := lim_unique U (by simp [avg, an])
  have hv' : meanOp U ψ v = μ • v := Module.End.mem_eigenspace_iff.1 hv
  rw [← meanOp_inner, hv', inner_smul_left, mul_eq_zero, inner_self_eq_zero] at z
  rcases z with z | z
  · exact μ0 ((map_eq_zero _).1 z)
  · exact v0 z

/-- The states that only turn their phase, their sums and limits. -/
def still : Submodule ℂ H := (Submodule.span ℂ {v | ∃ l : ℂ, U v = l • v}).topologicalClosure

omit [CompleteSpace H] in
theorem still_held {x : H} (hx : x ∈ still U) : Held b U x := by
  refine held_limit b U fun ε hε => ?_
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 hx ε hε
  refine ⟨y, ?_, by rwa [← dist_eq_norm]⟩
  refine Submodule.span_induction (p := fun y _ => Held b U y) (fun v hv => by obtain ⟨l, hl⟩ := hv; exact turns_held b U hl) ?_ (fun _ _ _ _ h k => h.add b U k) (fun z _ _ h => h.smul b U z) hy
  exact turns_held b U (l := 1) (by simp)

omit [CompleteSpace H] in
theorem partly_of_held {x : H} (x0 : x ≠ 0) (h : Held b U x) : Partly b U x := by
  have n0 : 0 < ‖x‖ := norm_pos_iff.2 x0
  obtain ⟨F, hF⟩ := h (‖x‖ / 2) (by linarith)
  refine ⟨‖x‖ ^ 2 / 2, by positivity, F, fun n => ?_⟩
  have := pow_lt_pow_left₀ (hF n) (norm_nonneg _) two_ne_zero
  rw [lost, after_norm] at this
  nlinarith

/-- **Held is the same as being a sum, or a limit of sums, of states that only turn their phase.** -/
theorem held_iff_still (x : H) : Held b U x ↔ x ∈ still U := by
  refine ⟨fun h => ?_, still_held b U⟩
  have cl : IsClosed (still U : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (still U) := cl.completeSpace_coe
  set p := (still U).starProjection x
  have hp : p ∈ still U := Submodule.starProjection_apply_mem _ _
  have hq : x - p ∈ (still U)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have qh : Held b U (x - p) := by
    have := h.add b U ((still_held b U hp).smul b U (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  by_contra nx
  have q0 : x - p ≠ 0 := fun k => nx (by rw [sub_eq_zero.1 k]; exact hp)
  obtain ⟨v, l, hv, ne⟩ := partly_meets b U (partly_of_held b U q0 qh)
  exact ne ((Submodule.mem_orthogonal _ _).1 hq v (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hv⟩)))

/-- **One share for all is as good as each share.** If each state keeps some share in some finite store at all ticks, then each state is held for each error. -/
theorem all_partly_iff : (∀ x : H, x ≠ 0 → Partly b U x) ↔ ∀ x : H, Held b U x := by
  refine ⟨fun h x => ?_, fun h x x0 => partly_of_held b U x0 (h x)⟩
  rw [held_iff_still]
  have cl : IsClosed (still U : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (still U) := cl.completeSpace_coe
  have hq : x - (still U).starProjection x ∈ (still U)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  by_contra nx
  have q0 : x - (still U).starProjection x ≠ 0 := fun k => nx (by rw [sub_eq_zero.1 k]; exact Submodule.starProjection_apply_mem _ _)
  obtain ⟨v, l, hv, ne⟩ := partly_meets b U (h _ q0)
  exact ne ((Submodule.mem_orthogonal _ _).1 hq v (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hv⟩)))

/-- **Held is the same as fitting finite rooms that the tick keeps**, up to each error. These rooms are the store that the rule itself keeps. -/
theorem held_iff_rooms (x : H) : Held b U x ↔ ∀ ε > 0, ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ (∀ v ∈ W, U v ∈ W) ∧ ∃ y ∈ W, ‖x - y‖ < ε := by
  constructor
  · intro h ε hε
    rw [held_iff_still] at h
    obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 h ε hε
    obtain ⟨t, ht, hyt⟩ := Submodule.mem_span_finite_of_mem_span hy
    refine ⟨Submodule.span ℂ (t : Set H), FiniteDimensional.span_finset ℂ t, fun v hv => ?_, y, hyt, by rwa [← dist_eq_norm]⟩
    refine Submodule.span_induction (p := fun v _ => U v ∈ Submodule.span ℂ (t : Set H)) (fun v hv => ?_) (by simp) (fun a c _ _ ha hc => by rw [map_add]; exact add_mem ha hc) (fun z a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hv
    obtain ⟨l, hl⟩ := ht hv
    rw [hl]; exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  · intro h
    refine held_limit b U fun ε hε => ?_
    obtain ⟨W, fd, keep, y, hy, d⟩ := h ε hε
    refine ⟨y, (held_iff_compact b U y).2 ?_, d⟩
    have inW (n : ℕ) : after U n y ∈ W := by
      induction n with
      | zero => exact hy
      | succ n ih => rw [after_succ]; exact keep _ ih
    have tb : TotallyBounded (Subtype.val '' Metric.closedBall (0 : W) ‖y‖) := ((isCompact_closedBall _ _).image continuous_subtype_val).totallyBounded
    refine tb.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨after U n y, inW n⟩, by simp [after_norm], rfl⟩
end core

/-! ## Compact in place of finite -/

section compact
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- **A register of finitely many dimensions comes back as near as one wants**, for each rule that keeps the distances. -/
theorem comes_near (f : E → E) (iso : Isometry f) (zero : f 0 = 0) (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ n, 0 < n ∧ ‖f^[n] x - x‖ < ε := by
  have it (n : ℕ) : Isometry f^[n] := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp iso
  have norm (n : ℕ) : ‖f^[n] x‖ = ‖x‖ := by
    have z : f^[n] 0 = 0 := Function.iterate_fixed zero n
    have := (it n).dist_eq x 0
    rwa [z, dist_zero_right, dist_zero_right] at this
  obtain ⟨a, -, φ, mono, lim⟩ := (isCompact_closedBall (0 : E) ‖x‖).tendsto_subseq (x := fun n => f^[n] x) fun n => by simp [norm n]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq ε hε
  have h := hN (N + 1) (by omega) N le_rfl
  have l := mono (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt l, ?_⟩
  have := (it (φ N)).dist_eq (f^[φ (N + 1) - φ N] x) x
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' l.le] at this
  rw [← dist_eq_norm, ← this]
  exact h

/-- **And each continuous reading of it is bounded for all time.** -/
theorem readings_bounded (f : E → E) (iso : Isometry f) (zero : f 0 = 0) (x : E) (F : E → ℝ) (hF : Continuous F) : ∃ C, ∀ n, |F (f^[n] x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) ‖x‖).exists_bound_of_continuousOn hF.continuousOn
  have it (n : ℕ) : Isometry f^[n] := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp iso
  refine ⟨C, fun n => hC _ ?_⟩
  have z : f^[n] 0 = 0 := Function.iterate_fixed zero n
  have := (it n).dist_eq x 0
  rw [z] at this
  rw [Metric.mem_closedBall, this, dist_zero_right]

end compact

end PersistenceMechanics.CoherentRecord
