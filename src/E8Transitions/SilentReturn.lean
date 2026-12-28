import E8Transitions.SilentPair
import PersistenceMechanics.Direction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# What a closed silent step cannot force

On the finite addresses of ClockStep the whole propagator returns near
identity. This applies to continuous readings of the two-wave state,
including joint meeting weight. Repeated detection, a first-return law and
an infinite lattice require separate arguments.

A common bill also allows opposite link phases in a transverse mode.
The abstract recurrence test extends to any finite closed matter and field
unitary with a continuous measure of disagreement.
-/
noncomputable section
namespace E8Transitions.SilentReturn
open Matrix Filter Topology

open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

private theorem each (unit : Uᴴ * U = 1) (n : ℕ) : (U ^ n)ᴴ * U ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ,
        unit, Matrix.mul_one, ih]

private theorem cluster (unit : Uᴴ * U = 1) :
    ∃ (A : Matrix ι ι ℂ) (f : ℕ → ℕ), StrictMono f ∧
      Tendsto (fun n => U ^ f n) atTop (𝓝 A) := by
  have h (j : ℕ) : U ^ j ∈ Metric.closedBall (0 : Matrix ι ι ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary ⟨each unit j, mul_eq_one_comm.mp (each unit j)⟩
  obtain ⟨A, _, f, mono, conv⟩ := (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).tendsto_subseq h
  exact ⟨A,f,mono,conv⟩

private theorem diff {f : ℕ → ℕ} (mono : StrictMono f) :
    Tendsto (fun n => f (n+n) - f n) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  change n ≤ f (n+n) - f n
  have step (k : ℕ) : f n + k ≤ f (n+k) := by
    induction k with
    | zero => simp
    | succ k ihk => exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk (mono (Nat.lt_succ_self _)))
  have := step n
  omega

private theorem paired {A : Matrix ι ι ℂ} {f : ℕ → ℕ}
    (conv : Tendsto (fun n => U ^ f n) atTop (𝓝 A)) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => (U ^ f n)ᴴ * U ^ f (g n)) atTop (𝓝 (Aᴴ * A)) := by
  have right : Tendsto (fun n => U ^ f (g n)) atTop (𝓝 A) := conv.comp hg
  have left : Tendsto (fun n => (U ^ f n)ᴴ) atTop (𝓝 Aᴴ) := conv.star
  exact left.mul right

/-- All powers return arbitrarily late along a common subsequence. -/
theorem returns (unit : Uᴴ * U = 1) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun j => U ^ n j) atTop (𝓝 1) := by
  obtain ⟨A,f,mono,conv⟩ := cluster unit
  have ha : Aᴴ * A = 1 := by
    apply tendsto_nhds_unique (paired conv id tendsto_id)
    simp only [id_eq, each unit]
    exact tendsto_const_nhds
  have dbl : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  refine ⟨_, diff mono, ?_⟩
  have limit := paired conv _ dbl
  rw [ha] at limit
  refine limit.congr' (Eventually.of_forall fun n => ?_)
  have eq : U ^ f (n+n) = U ^ f n * U ^ (f (n+n) - f n) := by
    rw [← pow_add, Nat.add_sub_of_le (mono.monotone (Nat.le_add_right n n))]
  rw [eq, ← Matrix.mul_assoc, each unit, one_mul]
/-- Any continuous meeting probability that starts positive returns near
that value arbitrarily late. This excludes every vanishing upper bound. -/
theorem no_thinning {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (unit : Uᴴ * U = 1)
    (P : Matrix ι ι ℂ → ℝ) (cont : Continuous P) (start : 0 < P 1)
    {b : ℕ → ℝ} (thin : Tendsto b atTop (𝓝 0)) :
    ¬ ∀ᶠ n in atTop, P (U ^ n) ≤ b n := by
  obtain ⟨n, hn, lim⟩ := returns unit
  intro h
  exact start.not_ge (le_of_tendsto_of_tendsto (cont.continuousAt.tendsto.comp lim)
    (thin.comp hn) (hn.eventually h))

/-- Returning to the original slot in both the particle and the conjugate
vacancy channel is one contribution to a meeting. For equal initial slots
this product probability starts at one. Even this term has no cubic tail. -/
theorem pair_return {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (unit : Uᴴ * U = 1) (i : ι) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop, ‖(U ^ n) i i‖ ^ 4 ≤ C * (1 / (n : ℝ)^3) := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop
  have thin : Tendsto (fun n : ℕ => C * (1 / (n : ℝ)^3)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop t)
  exact no_thinning unit (fun M => ‖M i i‖ ^ 4) (by fun_prop) (by simp) thin

open ClockStep RootHop E8Action

/-- The actual finite addresses of RootHop. P may read any initial packet,
including both outputs together. It must start with positive meeting weight.
No intermediate measurements, resets or absorbing boundary are made. -/
theorem silent_no_tail (c m : ℝ)
    (P : Matrix (Address × Fin 4) (Address × Fin 4) ℂ → ℝ)
    (cont : Continuous P) (start : 0 < P 1)
    {b : ℕ → ℝ} (thin : Tendsto b atTop (𝓝 0)) :
    let H := ∑ d ∈ insert 0 silent, move d (turn c m d)
    let U := ticked (move (cut RestTicks.stillTick) 1) H
    H * U = U * H ∧ ¬ ∀ᶠ n in atTop, P (U ^ n) ≤ b n := by
  obtain ⟨bill, unit, _⟩ := matter_step c m 1 (by simp)
  exact ⟨bill, no_thinning unit P cont start thin⟩

open SilentLight SilentPair

/-- Read a link at the origin in midpoint convention. The common complex
factor is the time dependence of a single positive-frequency mode. -/
def atLink (q : ℝ) (f : Fin 6 → ℝ) (z : ℂ) (i : Fin 6) : ℂ :=
  f i * Complex.exp (Complex.I * ((q / 2 * six i 0 : ℝ) : ℂ)) * z

/-- The two sides 1 and 5 leave the same site of triangle 0. In the y+z
polarization their x midpoints agree and their drives cancel forever.
This is in the specified transverse gauge. The positive eigenvalue
distinguishes this mode from a flat change of frame. -/
theorem opposite_links {q : ℝ} (hq : 0 < q) (hp : q < Real.pi) :
    ∃ (f : Fin 6 → ℝ) (eigen : ℝ), 0 < eigen ∧ stiffness q f = eigen • f ∧
      triangle 0 = (1,0,5) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖atLink q f z 1‖ = 1 ∧ atLink q f z 5 = -atLink q f z 1 ∧
        Complex.normSq (atLink q f z 1 + atLink q f z 5) = 0 := by
  let f := transverseField 1 + transverseField 2
  refine ⟨f, 4 * (1 - Real.cos (q/2)), ?_, ?_, rfl, ?_⟩
  · have c : Real.cos (q/2) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
    rw [Real.cos_zero] at c
    linarith
  · have add : stiffness q f = stiffness q (transverseField 1) + stiffness q (transverseField 2) := by
      funext i
      simp only [stiffness, f, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [add, light_mode q (Or.inl rfl), light_mode q (Or.inr rfl), ← smul_add]
  · intro z hz
    have e : atLink q f z 5 = -atLink q f z 1 := by
      simp [atLink, f, transverseField, six]
    refine ⟨?_, e, by rw [e]; exact PersistenceMechanics.Direction.out_of_step _⟩
    have u : ‖Complex.exp (Complex.I * ((q/2 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    unfold atLink
    rw [norm_mul, norm_mul, hz, show f 1 = 1 by simp [f, transverseField, six],
      show six 1 0 = 1 by rfl, Int.cast_one, mul_one, mul_one, u]
    simp

end E8Transitions.SilentReturn
