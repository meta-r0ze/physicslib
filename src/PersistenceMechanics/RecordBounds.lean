import PersistenceMechanics.CoherentRecord
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# What has to stay bounded: a list, and models that tell the entries apart

An amplitude on configurations with a price `κ`, with finitely many configurations below each budget.

| Condition | Says | Implies the next | The way back fails |
| --- | --- | --- | --- |
| `InBudget` | Each configuration in the state costs at most `B` | `mean_of_budget` | `no_top` |
| `MeanLe` | The mean price is at most `C` | `store_of_mean`, `held_of_mean` | `held_without_mean` |
| `Held` | For each error one finite store at all ticks | `partly_of_held` | `partly_not_held` |
| `Partly` | Some share in one finite store at all ticks | | |

* `held_without_mean`: rings of all lengths, each with one dear place. Each state is held, the mean is finite at each tick, and it has no bound. So the price a state is read at is not the store that it needs.
* **For all states at once the last two are one** (`CoherentRecord.all_partly_iff`). The first three stay three.

**Reading.** `reads_near`: a reading with a bound changes by at most twice its bound times the error. `price_far`: a price without a top has no such law: as near as one wants to a state with a small price there is one with a mean above each bound. So if the record that has to be kept **is** the price, `Held` is not enough, and a bounded mean has to be asked for.

**Who pays?** `mean_of_kept`: a number that is kept and lies above the price bounds the mean. It can be of any kind. `mirror`: **there is a rule in which all roads are open, no price of the configurations is kept, and each state comes back after two ticks.** So the lack of a classical price that is kept says nothing against a record that lasts. What it excludes is a budget that is read from the configurations and kept along each road.

**Rules that move configurations.** `Carries`. `nothing_stays`: if no configuration comes back, the share in each finite store goes to zero, for each state. `all_held`: if each comes back, each state is held.

**What the pillars ask of an amplitude.**

| Pillar | In PM | For an amplitude |
| --- | --- | --- |
| Capacity | A finite state space in each budget (`Requirements`), one store | `InBudget` if the store is exact, `Held` if it may have an error |
| Margin | A tolerance (`MinimumMargin.Persistent` has one radius) | The error in `Held` and `Partly` |
| Map | Distinctions are kept and can be had back | The tick keeps all angles. `Returns` |
| Protocol | Parts stay in step | Not used here |
| Toll | A price for each tick | `κ`. It is work only if it is billed (`OperationalBilling`) |
| Governor | A gain of at most one | The norm. It says nothing on `κ` |

**The identification that is missing.** Is the record of a coherent system (1) each configuration in it, (2) the mean of its price, or (3) the amplitude up to an error? PM does not say. (3) follows from Capacity and Margin if the record is the amplitude and the store may have an error. (2) follows if the price of each tick is billed as work against a finite service (`OperationalBilling`, `CapacityPartitioning.service_balance`), which is a premise there and not a result. (1) is the exact store.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace Classical
namespace PersistenceMechanics.RecordBounds
open CoherentRecord

variable {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis S ℂ H)

/-! ## A price -/

/-- All configurations of the state cost at most `B`. -/
def InBudget (κ : S → ℝ) (B : ℝ) (x : H) : Prop := ∀ s, ⟪b s, x⟫_ℂ ≠ 0 → κ s ≤ B

/-- The mean price is at most `C`. For a price that is not negative this is a bound on each finite part of the sum. -/
def MeanLe (κ : S → ℝ) (C : ℝ) (x : H) : Prop := ∀ F : Finset S, ∑ s ∈ F, κ s * ‖⟪b s, x⟫_ℂ‖ ^ 2 ≤ C

/-- **A budget bounds the mean.** -/
theorem mean_of_budget {κ : S → ℝ} {B : ℝ} (hB : 0 ≤ B) {x : H} (h : InBudget b κ B x) : MeanLe b κ (B * ‖x‖ ^ 2) x := by
  intro F
  refine (sum_le_sum fun s _ => (?_ : _ ≤ B * ‖⟪b s, x⟫_ℂ‖ ^ 2)).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (share_le b F x) hB)
  by_cases k : ⟪b s, x⟫_ℂ = 0
  · simp [k]
  · exact mul_le_mul_of_nonneg_right (h s k) (sq_nonneg _)

/-- **A bounded mean needs a finite store only**, for each error, and the same one for all states with this mean. -/
theorem store_of_mean {κ : S → ℝ} (_pos : ∀ s, 0 ≤ κ s) (few : ∀ B, {s | κ s ≤ B}.Finite) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset S, ∀ x : H, MeanLe b κ C x → ‖x - cut b F x‖ < ε := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ C / B < ε ^ 2 := by
    refine ⟨(|C| + 1) / ε ^ 2, by positivity, ?_⟩
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [le_abs_self C, sq_pos_of_pos hε]
  refine ⟨(few B).toFinset, fun x h => lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ hB)⟩
  set F := (few B).toFinset
  rw [lost, sub_le_iff_le_add]
  refine hasSum_le_of_sum_le (weights b x) fun G => ?_
  rw [← sum_filter_add_sum_filter_not G (· ∈ F)]
  have a : ∑ s ∈ G with s ∈ F, ‖⟪b s, x⟫_ℂ‖ ^ 2 ≤ share b F x := share_mono b (fun s hs => (mem_filter.1 hs).2) x
  have c : ∑ s ∈ G with s ∉ F, ‖⟪b s, x⟫_ℂ‖ ^ 2 ≤ C / B := by
    rw [le_div_iff₀ hB0, sum_mul]
    refine (sum_le_sum fun s hs => ?_).trans (h (G.filter (· ∉ F)))
    have : B < κ s := by
      have := (mem_filter.1 hs).2
      simpa [F] using this
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
  linarith

variable (U : H ≃ₗᵢ[ℂ] H)

/-- **A mean that is bounded at all ticks makes the state held.** -/
theorem held_of_mean {κ : S → ℝ} (pos : ∀ s, 0 ≤ κ s) (few : ∀ B, {s | κ s ≤ B}.Finite) {C : ℝ} {x : H} (h : ∀ n, MeanLe b κ C (after U n x)) : Held b U x := fun _ hε => by
  obtain ⟨F, hF⟩ := store_of_mean b pos few C hε
  exact ⟨F, fun n => hF _ (h n)⟩

/-- **A number that is kept and lies above the mean price bounds it**, of any kind: it need not be read from the configurations. -/
theorem mean_of_kept {κ : S → ℝ} (G : H → ℝ) (kept : ∀ x, G (U x) = G x) (above : ∀ x, MeanLe b κ (G x) x) (x : H) (n : ℕ) : MeanLe b κ (G x) (after U n x) := by
  have : G (after U n x) = G x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [after_succ, kept, ih]
  rw [← this]; exact above _

/-! ## What a small error can read -/

/-- **A bounded reading changes little.** -/
theorem reads_near (A : H →L[ℂ] H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ‖ ≤ 2 * ‖A‖ * ‖x - y‖ := by
  have e : ⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ = ⟪x - y, A x⟫_ℂ + ⟪y, A (x - y)⟫_ℂ := by rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  have a := norm_inner_le_norm (𝕜 := ℂ) (x - y) (A x)
  have c := norm_inner_le_norm (𝕜 := ℂ) y (A (x - y))
  have a' := A.le_opNorm x
  have c' := A.le_opNorm (x - y)
  rw [hx, mul_one] at a'
  rw [hy, one_mul] at c
  have := norm_add_le ⟪x - y, A x⟫_ℂ ⟪y, A (x - y)⟫_ℂ
  nlinarith [norm_nonneg (x - y), mul_le_mul_of_nonneg_left a' (norm_nonneg (x - y))]

/-- **A price without a top does not.** As near as one wants to a configuration there is a state with a mean above each bound. -/
theorem price_far {κ : S → ℝ} (_pos : ∀ s, 0 ≤ κ s) (high : ∀ B, ∃ s, B < κ s) (s₀ : S) {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∃ y : H, ‖b s₀ - y‖ < ε ∧ ¬MeanLe b κ C y := by
  obtain ⟨s, hs⟩ := high (max (κ s₀) (|C| / (ε / 2) ^ 2))
  have ne : s ≠ s₀ := fun h => by rw [h] at hs; exact absurd (le_max_left _ _) (not_le.2 hs)
  have o := orthonormal_iff_ite.1 b.orthonormal
  refine ⟨b s₀ + ((ε / 2 : ℝ) : ℂ) • b s, ?_, fun h => ?_⟩
  · rw [sub_add_cancel_left, norm_neg, norm_smul, b.orthonormal.1 s, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · have k := h {s}
    rw [sum_singleton, inner_add_right, inner_smul_right, o, o, ite_eq_right ne, ite_eq_left rfl, zero_add, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at k
    have := (le_max_right (κ s₀) (|C| / (ε / 2) ^ 2)).trans_lt hs
    rw [div_lt_iff₀ (by positivity)] at this
    linarith [le_abs_self C]

/-! ## Rules that move configurations -/

/-- The rule takes each configuration to one configuration, with some phase. -/
def Carries (σ : S → S) : Prop := ∀ s, ∃ z : ℂ, ‖z‖ = 1 ∧ U (b s) = z • b (σ s)

variable {U b}

theorem Carries.goes {σ : S → S} (h : Carries b U σ) (n : ℕ) (s : S) : ∃ z : ℂ, ‖z‖ = 1 ∧ after U n (b s) = z • b (σ^[n] s) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp [after]⟩
  | succ n ih =>
    obtain ⟨z, hz, e⟩ := ih
    obtain ⟨w, hw, k⟩ := h (σ^[n] s)
    exact ⟨z * w, by rw [norm_mul, hz, hw, one_mul], by rw [after_succ, e, map_smul, k, smul_smul, Function.iterate_succ_apply']⟩

theorem after_inner (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (x y : H) : ⟪after U n x, after U n y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after_succ, after_succ, U.inner_map_map, ih]

theorem Carries.weight {σ : S → S} (h : Carries b U σ) (n : ℕ) (s : S) (x : H) : ‖⟪b (σ^[n] s), after U n x⟫_ℂ‖ = ‖⟪b s, x⟫_ℂ‖ := by
  obtain ⟨z, hz, e⟩ := h.goes n s
  have := after_inner U n (b s) x
  rw [e, inner_smul_left] at this
  rw [← this, norm_mul, RCLike.norm_conj, hz, one_mul]

/-- **If no configuration comes back, nothing stays**: the share of each state in each finite store goes to zero. -/
theorem Carries.nothing_stays {σ : Equiv.Perm S} (h : Carries b U σ) (new : ∀ s, ∀ n > 0, σ^[n] s ≠ s) (x : H) (F : Finset S) : Tendsto (fun n => share b F (after U n x)) atTop (𝓝 0) := by
  have z : Tendsto (fun s => ‖⟪b s, x⟫_ℂ‖ ^ 2) cofinite (𝓝 0) := (weights b x).summable.tendsto_cofinite_zero
  have one (s : S) : Tendsto (fun n => ‖⟪b s, after U n x⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have inj : Function.Injective fun n : ℕ => (σ.symm)^[n] s := by
      have far (i j : ℕ) (ij : i < j) : (σ.symm)^[i] s ≠ (σ.symm)^[j] s := fun e => by
        have l (n : ℕ) (t : S) : σ^[n] ((σ.symm)^[n] t) = t := Function.LeftInverse.iterate (fun y => σ.apply_symm_apply y) n t
        refine new s (j - i) (Nat.sub_pos_of_lt ij) ?_
        have e2 := congrArg (fun t => σ^[j] t) e
        simp only [l] at e2
        rw [show j = (j - i) + i by omega, Function.iterate_add_apply, l] at e2
        exact e2
      intro i j e
      rcases lt_trichotomy i j with k | k | k
      · exact absurd e (far i j k)
      · exact k
      · exact absurd e.symm (far j i k)
    refine (z.comp (Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite)).congr fun n => ?_
    have := h.weight n ((σ.symm)^[n] s) x
    rw [Function.LeftInverse.iterate (fun y => σ.apply_symm_apply y) n s] at this
    simp only [Function.comp]
    rw [this]
  have := tendsto_finsetSum F fun s _ => one s
  simpa [share] using this

/-- So no state is held, not even partly. -/
theorem Carries.not_partly {σ : Equiv.Perm S} (h : Carries b U σ) (new : ∀ s, ∀ n > 0, σ^[n] s ≠ s) (x : H) : ¬Partly b U x := by
  rintro ⟨δ, hδ, F, hF⟩
  have := ge_of_tendsto (h.nothing_stays new x F) (Eventually.of_forall hF)
  linarith

/-- **If each configuration comes back, each state is held.** -/
theorem Carries.all_held {σ : S → S} (h : Carries b U σ) (back : ∀ s, ∃ n > 0, σ^[n] s = s) (x : H) : Held b U x := by
  have one (s : S) : Held b U (b s) := by
    intro ε hε
    obtain ⟨N, hN, e⟩ := back s
    refine ⟨(range N).image fun n => σ^[n] s, fun n => ?_⟩
    obtain ⟨z, -, k⟩ := h.goes n s
    have m : σ^[n] s ∈ (range N).image fun n => σ^[n] s := by
      refine mem_image.2 ⟨n % N, mem_range.2 (Nat.mod_lt _ hN), ?_⟩
      exact Function.IsPeriodicPt.iterate_mod_apply e n
    have c : cut b ((range N).image fun n => σ^[n] s) (b (σ^[n] s)) = b (σ^[n] s) := by
      have o := orthonormal_iff_ite.1 b.orthonormal
      rw [cut, sum_eq_single_of_mem _ m fun t _ ht => by rw [o, ite_eq_right ht, zero_smul]]
      rw [o, ite_eq_left rfl, one_smul]
    rw [k, cut_smul, c, sub_self, norm_zero]; exact hε
  have fin (F : Finset S) (c : S → ℂ) : Held b U (∑ s ∈ F, c s • b s) := by
    induction F using Finset.induction_on with
    | empty => rw [sum_empty]; exact turns_held b U (l := 1) (by simp)
    | insert s F hs ih => rw [sum_insert hs]; exact ((one s).smul b U _).add b U ih
  refine held_limit b U fun ε hε => ?_
  obtain ⟨F, hF⟩ := fits b x hε
  exact ⟨cut b F x, fin F _, hF⟩

variable (b) [CompleteSpace H]

/-- A rule that moves configurations, with no phase. -/
def move (σ : Equiv.Perm S) : H ≃ₗᵢ[ℂ] H :=
  b.repr.trans (HilbertBasis.mk (v := b ∘ σ) (b.orthonormal.comp σ σ.injective) (by rw [σ.surjective.range_comp, b.dense_span])).repr.symm

theorem move_apply (σ : Equiv.Perm S) (s : S) : move b σ (b s) = b (σ s) := by
  rw [move, LinearIsometryEquiv.trans_apply, b.repr_self, HilbertBasis.repr_symm_single, HilbertBasis.coe_mk]; rfl

theorem move_carries (σ : Equiv.Perm S) : Carries b (move b σ) σ := fun s => ⟨1, by simp, by rw [move_apply, one_smul]⟩

/-! ## Models that tell the conditions apart -/

omit [CompleteSpace H] in
/-- A state with given amplitudes. -/
theorem exists_state (c : S → ℂ) (h : Summable fun s => ‖c s‖ ^ 2) : ∃ x : H, ∀ s, ⟪b s, x⟫_ℂ = c s := by
  have m : Memℓp c 2 := memℓp_gen (by simpa using h)
  exact ⟨b.repr.symm ⟨c, m⟩, fun s => by rw [← b.repr_apply_apply]; simp⟩

omit [CompleteSpace H] in
/-- **A bounded mean and no top.** A state at rest with a share at each price. -/
theorem no_top (b : HilbertBasis ℕ ℂ H) : ∃ x : H, (∀ n, after (LinearIsometryEquiv.refl ℂ H) n x = x) ∧ (∃ C, MeanLe b (fun n => (n : ℝ)) C x) ∧ ∀ B, ¬InBudget b (fun n => (n : ℝ)) B x := by
  have s2 : Summable fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)
  have e (n : ℕ) : ‖((1 / 2 : ℂ)) ^ n‖ ^ 2 = (1 / 4 : ℝ) ^ n := by rw [norm_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨x, hx⟩ := exists_state b (fun n => (1 / 2 : ℂ) ^ n) (by simp only [e]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine ⟨x, fun n => ?_, ⟨∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ n, fun F => ?_⟩, fun B h => ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih => rw [after_succ, ih]; rfl
  · simp only [hx, e]; exact s2.sum_le_tsum F fun n _ => by positivity
  · obtain ⟨n, hn⟩ := exists_nat_gt B
    exact absurd (h n (by rw [hx]; exact pow_ne_zero _ (by norm_num))) (not_le.2 hn)

/-- Rings of all lengths. On the ring `n` the last place costs `8ⁿ`, each other one `n`. -/
abbrev Rings := Σ n : ℕ, Fin (n + 1)

def ringPrice (s : Rings) : ℝ := if s.2.val = s.1 then 8 ^ s.1 else s.1

def ringTurn : Equiv.Perm Rings := Equiv.sigmaCongrRight fun n => finRotate (n + 1)

theorem ring_goes (n : ℕ) (m : ℕ) (i : Fin (m + 1)) : ringTurn^[n] ⟨m, i⟩ = ⟨m, (finRotate (m + 1))^[n] i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

theorem ring_place {n m : ℕ} (h : n ≤ m) : ((finRotate (m + 1))^[n] 0).val = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := ih (by omega)
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add_one_of_lt (by rw [Fin.lt_def, k, Fin.val_last]; omega), k]

theorem ring_back (s : Rings) : ∃ n > 0, ringTurn^[n] s = s := by
  obtain ⟨m, i⟩ := s
  obtain ⟨n, hn, h⟩ := Function.mem_periodicPts.1 ((finRotate (m + 1)).injective.mem_periodicPts i)
  exact ⟨n, hn, by rw [ring_goes]; exact congrArg _ h⟩

/-- **Held, a finite mean at each tick, and no bound on the mean.** So a finite store for each error does not bound the price. -/
theorem held_without_mean (b : HilbertBasis Rings ℂ H) : (∀ B, {s | ringPrice s ≤ B}.Finite) ∧ (∀ x : H, Held b (move b ringTurn) x) ∧ ∃ x : H, (∀ n, ∃ C, MeanLe b ringPrice C (after (move b ringTurn) n x)) ∧ ¬∃ C, ∀ n, MeanLe b ringPrice C (after (move b ringTurn) n x) := by
  have low (s : Rings) : (s.1 : ℝ) ≤ ringPrice s := by
    unfold ringPrice; split_ifs
    · have : s.1 < 8 ^ s.1 := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this.le
    · exact le_rfl
  refine ⟨fun B => ?_, (move_carries b ringTurn).all_held ring_back, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge B
    have : {s : Rings | s.1 ∈ Set.Iic N}.Finite := by
      have := Set.Finite.sigma (Set.finite_Iic N) (t := fun n : ℕ => (Set.univ : Set (Fin (n + 1)))) fun _ _ => Set.finite_univ
      exact this.subset fun s hs => ⟨hs, trivial⟩
    exact this.subset fun s hs => by
      have := (low s).trans (le_trans hs hN)
      exact_mod_cast this
  let c : Rings → ℂ := fun s => if s.2.val = 0 then (1 / 2 : ℂ) ^ s.1 else 0
  have e (n : ℕ) : ‖((1 / 2 : ℂ)) ^ n‖ ^ 2 = (1 / 4 : ℝ) ^ n := by rw [norm_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  have inj : Function.Injective fun n : ℕ => (⟨n, 0⟩ : Rings) := fun a b h => congrArg Sigma.fst h
  have out (f : Rings → ℝ) (hf : ∀ s : Rings, s.2.val ≠ 0 → f s = 0) : ∀ s ∉ Set.range (fun n : ℕ => (⟨n, 0⟩ : Rings)), f s = 0 := fun s hs => hf s fun k => hs ⟨s.1, by obtain ⟨m, i⟩ := s; exact congrArg _ (Fin.ext k.symm)⟩
  have sc : Summable fun s => ‖c s‖ ^ 2 := by
    refine (inj.summable_iff (out _ fun s hs => by simp only [c, hs, ite_false, norm_zero]; norm_num)).1 ?_
    have : ((fun s => ‖c s‖ ^ 2) ∘ fun n : ℕ => (⟨n, 0⟩ : Rings)) = fun n : ℕ => (1 / 4 : ℝ) ^ n := by funext n; simp only [Function.comp, c, Fin.val_zero, ite_true, e]
    rw [this]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := exists_state b c sc
  have w (n : ℕ) (s : Rings) : ‖⟪b (ringTurn^[n] s), after (move b ringTurn) n x⟫_ℂ‖ ^ 2 = if s.2.val = 0 then (1 / 4 : ℝ) ^ s.1 else 0 := by
    rw [(move_carries b ringTurn).weight n s x, hx]
    simp only [c]; split_ifs
    · exact e _
    · simp
  refine ⟨x, fun n => ?_, ?_⟩
  · -- at the tick `n` a state costs at most its ring and `8ⁿ`
    have top (m : ℕ) : ringPrice (ringTurn^[n] ⟨m, 0⟩) ≤ m + 8 ^ n := by
      rw [ring_goes]
      unfold ringPrice; dsimp only
      split_ifs with h
      · have : m ≤ n := by
          by_contra k
          rw [ring_place (by omega)] at h; omega
        have : (8 : ℝ) ^ m ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · linarith [show (0 : ℝ) < 8 ^ n by positivity]
    have s2 : Summable fun m : ℕ => ((m : ℝ) + 8 ^ n) * (1 / 4 : ℝ) ^ m := by
      have a : Summable fun m : ℕ => (m : ℝ) * (1 / 4 : ℝ) ^ m := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)
      have c := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left ((8 : ℝ) ^ n)
      exact (a.add c).congr fun m => by ring
    let g : Rings → ℝ := fun s => if s.2.val = 0 then ((s.1 : ℝ) + 8 ^ n) * (1 / 4 : ℝ) ^ s.1 else 0
    have sg : Summable g := by
      refine (inj.summable_iff (out _ fun s hs => by simp only [g, hs, ite_false])).1 ?_
      have : (g ∘ fun n : ℕ => (⟨n, 0⟩ : Rings)) = fun m : ℕ => ((m : ℝ) + 8 ^ n) * (1 / 4 : ℝ) ^ m := by funext m; simp [g]
      rw [this]; exact s2
    refine ⟨∑' s, g s, fun F => ?_⟩
    have l (s : Rings) : ringTurn^[n] ((ringTurn.symm)^[n] s) = s := Function.LeftInverse.iterate (fun y => ringTurn.apply_symm_apply y) n s
    have inj' : Function.Injective ((ringTurn.symm)^[n]) := ringTurn.symm.injective.iterate n
    refine le_trans ?_ (sg.sum_le_tsum (F.image ((ringTurn.symm)^[n])) fun s _ => by simp only [g]; split_ifs <;> positivity)
    rw [sum_image inj'.injOn]
    refine sum_le_sum fun s _ => ?_
    have k := w n ((ringTurn.symm)^[n] s)
    rw [l] at k
    rw [k]
    simp only [g]
    split_ifs with z
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have t := top ((ringTurn.symm)^[n] s).1
      have q : (⟨((ringTurn.symm)^[n] s).1, 0⟩ : Rings) = (ringTurn.symm)^[n] s := by
        generalize (ringTurn.symm)^[n] s = u at z ⊢
        obtain ⟨m, i⟩ := u
        exact congrArg _ (Fin.ext z.symm)
      rw [q, l] at t; exact t
    · simp
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := hC n {ringTurn^[n] ⟨n, 0⟩}
    rw [sum_singleton, w n ⟨n, 0⟩] at h
    have p : ringPrice (ringTurn^[n] ⟨n, 0⟩) = 8 ^ n := by
      rw [ring_goes]; unfold ringPrice; dsimp only; rw [ring_place le_rfl, ite_eq_left rfl]
    rw [p] at h
    simp only [Fin.val_zero, ite_true] at h
    rw [← mul_pow] at h
    norm_num at h
    have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    linarith

/-- **One share is not each share.** A state of two parts, one at rest and one that goes away for ever: a share stays, and it is not held. -/
theorem partly_not_held (b : HilbertBasis (Option ℤ) ℂ H) : let σ : Equiv.Perm (Option ℤ) := Equiv.optionCongr (Equiv.addRight 1)
    Partly b (move b σ) (b none + b (some 0)) ∧ ¬Held b (move b σ) (b none + b (some 0)) := by
  intro σ
  have o := orthonormal_iff_ite.1 b.orthonormal
  have a (n : ℕ) : after (move b σ) n (b none) = b none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [after_succ, ih, move_apply]; rfl
  have c (n : ℕ) : after (move b σ) n (b (some 0)) = b (some (n : ℤ)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [after_succ, ih, move_apply]; simp [σ]
  refine ⟨⟨1, one_pos, {none}, fun n => ?_⟩, fun h => ?_⟩
  · rw [after_plus, a, c, share, sum_singleton, inner_add_right, o, o]; simp
  · have k := h.add b (move b σ) ((turns_held b (move b σ) (v := b none) (l := 1) (by rw [move_apply, one_smul]; rfl)).smul b (move b σ) (-1))
    rw [neg_one_smul, add_neg_cancel_comm] at k
    obtain ⟨δ, hδ, F, hF⟩ := partly_of_held b (move b σ) (by intro z; have := b.orthonormal.1 (some 0); rw [z, norm_zero] at this; exact zero_ne_one this) k
    obtain ⟨n, hn⟩ : ∃ n : ℕ, some (n : ℤ) ∉ F := by
      by_contra q
      push Not at q
      exact Set.infinite_range_of_injective (f := fun n : ℕ => some (n : ℤ)) (fun i j e => by simpa using e) (F.finite_toSet.subset (Set.range_subset_iff.2 q))
    have := hF n
    rw [c, share, sum_eq_zero fun s hs => by rw [o, ite_eq_right (fun e => hn (by rw [← e]; exact hs))]; simp] at this
    linarith

omit [CompleteSpace H] in
/-- **No classical price is kept, all roads are open, and each state comes back after two ticks.** The rule turns the sign of all that is at right angles to one state with a share everywhere. -/
theorem mirror [Infinite S] {v : H} (hv : ∀ s, ⟪b s, v⟫_ℂ ≠ 0) : let U := (Submodule.span ℂ {v}).reflection
    (∀ s t, s ≠ t → ⟪b t, U (b s)⟫_ℂ ≠ 0) ∧ (∀ x, U (U x) = x) ∧ (∀ x, Held b U x) ∧
    ¬∃ G : S → ℝ, (∀ s t, ⟪b t, U (b s)⟫_ℂ ≠ 0 → G t = G s) ∧ ∀ B, {s | G s ≤ B}.Finite := by
  intro U
  have o := orthonormal_iff_ite.1 b.orthonormal
  have v0 : v ≠ 0 := by rintro rfl; exact hv (Classical.arbitrary S) (inner_zero_right _)
  have open' : ∀ s t, s ≠ t → ⟪b t, U (b s)⟫_ℂ ≠ 0 := fun s t st => by
    have e : U (b s) = (2 : ℂ) • (⟪v, b s⟫_ℂ / (‖v‖ : ℂ) ^ 2) • v - b s := by
      simp only [U, Submodule.reflection_singleton_apply]
      rw [ofNat_smul_eq_nsmul ℂ 2]
      rfl
    rw [e, inner_sub_right, inner_smul_right, inner_smul_right, o, ite_eq_right (Ne.symm st), sub_zero]
    refine mul_ne_zero two_ne_zero (mul_ne_zero (div_ne_zero ?_ ?_) (hv t))
    · rw [← inner_conj_symm]; exact (map_ne_zero _).2 (hv s)
    · exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v0))
  have two : ∀ x, U (U x) = x := fun x => Submodule.reflection_reflection _ x
  refine ⟨open', two, fun x => ?_, ?_⟩
  · rw [held_iff_compact]
    refine (Set.toFinite {x, U x}).totallyBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    have : after U n x = x ∨ after U n x = U x := by
      induction n with
      | zero => exact .inl rfl
      | succ n ih => rw [after_succ]; rcases ih with h | h <;> rw [h]; exacts [.inr rfl, .inl (two x)]
    simpa using this
  · rintro ⟨G, kept, few⟩
    have s₀ := Classical.arbitrary S
    refine Set.infinite_univ ((few (G s₀)).subset fun t _ => ?_)
    by_cases h : s₀ = t
    · subst h; exact le_refl (G s₀)
    · exact (kept s₀ t (open' s₀ t h)).le

end PersistenceMechanics.RecordBounds
