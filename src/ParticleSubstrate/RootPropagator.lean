import ParticleSubstrate.RootTick
import ParticleSubstrate.ClockAxis
import E8Action.WallCoin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The fermion line as a 4D Euclidean kernel

`ClockAxis` puts the walk's clock on D₄ coordinate `0`, with one tick `τ` equal to one lattice step
along it. A field that the tick `U = rootTick a m0 k τ` carries forward, Fourier transformed along
that coordinate with frequency `z`, meets the lattice kernel

  `euclideanKernel a m0 k τ z = (e^{−iτz} − U)/τ`.

Its continuum is `continuumKernel a m0 k z = −i (z − H(k))`, with `H = WilsonRoots.hamiltonian`.
At a Euclidean frequency `z = −i k₀` the continuum kernel is `−k₀ + iH = i(H + ik₀)`, the
Hamiltonian form of the 4D Euclidean Dirac kernel (`euclidean_point`).

* `root_tick_first_order`: the root tick is `1 − iτH` up to `Cτ²`, uniformly in `k`
  (from `RootTick.root_tick_exp` and a uniform bound on `H`, `hamiltonian_bounded`).
* `kernel_limit`: the lattice kernel is the continuum kernel up to `Cτ`, uniformly in the spatial
  momentum and in `|z| ≤ R` (with `τR ≤ 1`). `euclidean_limit` states it at `z = −ik₀`.
* `kernel_periodic`: in a real frequency the kernel has period `2π/τ`: one time zone.
* `rootTick_unitary`: the tick is unitary (each root factor is a completed rotation of a symbol
  that squares to one, `symbol_sq`; the on-site factor is the exponential of a Hermitian matrix).
* `kernel_isUnit`: the lattice kernel is invertible at every Euclidean frequency `k₀ ≠ 0`, for every
  spatial momentum and tick. With `RootFermion.fixed_no_doubler` (no spatial doublers) these are
  the time-direction parts of Reisz's conditions for the line.

The rate of `kernel_limit` is first order in `τ`. The symmetric root word may give second order;
that is not claimed here. The physical record tick (`ClockScale.recordTick`) is not tied to `τ`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ParticleSubstrate.RootPropagator
open Matrix E8Action E8Action.ConcreteFermion ParticleSubstrate.AlignedRootWalk ParticleSubstrate.WilsonRoots
  ParticleSubstrate.RootTick
open scoped Matrix.Norms.Operator ComplexOrder
local instance {n : Type*} [Fintype n] : TopologicalSpace (Matrix n n ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local notation "M" => Matrix E8Action.ConcreteFermion.Sites E8Action.ConcreteFermion.Sites ℂ

/-! ## A uniform bound on `H` and the first-order tick -/

/-- **`H` is bounded uniformly in the momentum.** -/
lemma hamiltonian_bounded (a : Fin 3 → ℝ) (m0 : ℝ) :
    ∃ Hb : ℝ, 0 ≤ Hb ∧ ∀ k : Fin 3 → ℝ, ‖WilsonRoots.hamiltonian a m0 k‖ ≤ Hb := by
  have hA0 : 0 ≤ rateBound a := by unfold rateBound; positivity
  have hσ0 := symbolBound_nonneg
  refine ⟨AlignedRootWalk.order.length * (rateBound a * symbolBound) + ‖onsite m0‖,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA0 hσ0)) (norm_nonneg _),
    fun k => ?_⟩
  have hl := map_sum_norm_le AlignedRootWalk.order (fun r => (a (rootKind r) : ℂ) • symbol k r)
    (α := rateBound a * symbolBound) (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (rate_le a _) ((symbol_norm_le k r).trans (link_le_bound r hr))
        (norm_nonneg _) hA0)
  rw [ham_eq]
  exact (norm_add_le _ _).trans (by linarith)

/-- **The root tick is `1 − iτH` to first order**, uniformly in the momentum. -/
theorem root_tick_first_order (a : Fin 3 → ℝ) (m0 : ℝ) :
    ∃ C : ℝ, ∀ (k : Fin 3 → ℝ) {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      ‖rootTick a m0 k τ - (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k))‖ ≤
        C * τ ^ 2 := by
  obtain ⟨C, hC⟩ := root_tick_exp a m0
  obtain ⟨Hb, hb0, hb⟩ := hamiltonian_bounded a m0
  refine ⟨C + (Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2), fun k τ h0 h1 => ?_⟩
  have hT := hC k h0 h1
  have hm := mode_close (WilsonRoots.hamiltonian a m0 k) h0 h1
  have hH := hb k
  have hmono : ‖WilsonRoots.hamiltonian a m0 k‖ ^ 3 * Real.exp ‖WilsonRoots.hamiltonian a m0 k‖ +
      ‖WilsonRoots.hamiltonian a m0 k‖ ^ 2 / 2 ≤ Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2 := by
    have hn0 := norm_nonneg (WilsonRoots.hamiltonian a m0 k)
    have p3 := pow_le_pow_left₀ hn0 hH 3
    have p2 := pow_le_pow_left₀ hn0 hH 2
    have ex := Real.exp_le_exp.2 hH
    have := mul_le_mul p3 ex (Real.exp_pos _).le (pow_nonneg hb0 3)
    linarith
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg τ))
  calc ‖rootTick a m0 k τ - (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k))‖
      = ‖(rootTick a m0 k τ -
            E8Action.Execution.ModeRecord.modeUpdate (WilsonRoots.hamiltonian a m0 k) τ) +
          (E8Action.Execution.ModeRecord.modeUpdate (WilsonRoots.hamiltonian a m0 k) τ -
            (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k)))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * τ ^ 2 + (Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2) * τ ^ 2 := add_le_add hT hm'
    _ = _ := by ring

/-! ## The kernel and its continuum -/

/-- **The lattice kernel** along the clock axis: `(e^{−iτz} − U)/τ`. -/
def euclideanKernel (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) : M :=
  (1 / τ : ℝ) • (Complex.exp (-Complex.I * τ * z) • (1 : M) - rootTick a m0 k τ)

/-- **The continuum kernel** `−i (z − H)`. -/
def continuumKernel (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (z : ℂ) : M :=
  (-Complex.I) • (z • (1 : M) - WilsonRoots.hamiltonian a m0 k)

/-- At a Euclidean frequency `z = −ik₀` the continuum kernel is `−k₀ + iH`. -/
lemma euclidean_point (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (k0 : ℝ) :
    continuumKernel a m0 k (-(Complex.I * k0)) =
      (-(k0 : ℂ)) • (1 : M) + Complex.I • WilsonRoots.hamiltonian a m0 k := by
  have e : -Complex.I * -(Complex.I * (k0 : ℂ)) = -(k0 : ℂ) := by
    linear_combination (k0 : ℂ) * Complex.I_sq
  unfold continuumKernel
  rw [smul_sub, smul_smul, e, neg_smul Complex.I, sub_neg_eq_add]

/-- **One time zone:** in a real frequency the kernel has period `2π/τ`. -/
lemma kernel_periodic (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (z : ℂ) :
    euclideanKernel a m0 k τ (z + ((2 * Real.pi / τ : ℝ) : ℂ)) = euclideanKernel a m0 k τ z := by
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have e : -Complex.I * (τ : ℂ) * (z + ((2 * Real.pi / τ : ℝ) : ℂ)) =
      -Complex.I * τ * z - 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  unfold euclideanKernel
  rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- **The lattice kernel converges to the continuum kernel**, uniformly in the spatial momentum and
in bounded frequencies. -/
theorem kernel_limit (a : Fin 3 → ℝ) (m0 : ℝ) (R : ℝ) :
    ∃ C : ℝ, ∀ (k : Fin 3 → ℝ) (z : ℂ) {τ : ℝ}, 0 < τ → τ ≤ 1 → ‖z‖ ≤ R → τ * R ≤ 1 →
      ‖euclideanKernel a m0 k τ z - continuumKernel a m0 k z‖ ≤ C * τ := by
  obtain ⟨C0, hC0⟩ := root_tick_first_order a m0
  refine ⟨R ^ 2 + C0, fun k z τ hτ0 hτ1 hz hτR => ?_⟩
  have hD : τ • euclideanKernel a m0 k τ z =
      Complex.exp (-Complex.I * τ * z) • (1 : M) - rootTick a m0 k τ := by
    unfold euclideanKernel
    rw [smul_smul, mul_one_div_cancel hτ0.ne', one_smul]
  have key : τ • (euclideanKernel a m0 k τ z - continuumKernel a m0 k z) =
      (Complex.exp (-Complex.I * τ * z) - 1 - (-Complex.I * τ * z)) • (1 : M) -
        (rootTick a m0 k τ - (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k))) := by
    rw [smul_sub, hD]
    unfold continuumKernel
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    module
  have hx : ‖-Complex.I * (τ : ℂ) * z‖ ≤ τ * R := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hτ0]
    exact mul_le_mul_of_nonneg_left hz hτ0.le
  have hexp := Complex.norm_exp_sub_one_sub_id_le (hx.trans hτR)
  have hexp' : ‖Complex.exp (-Complex.I * τ * z) - 1 - (-Complex.I * τ * z)‖ ≤ R ^ 2 * τ ^ 2 := by
    refine hexp.trans ?_
    rw [show R ^ 2 * τ ^ 2 = (τ * R) ^ 2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hT := hC0 k hτ0.le hτ1
  have hnorm : τ * ‖euclideanKernel a m0 k τ z - continuumKernel a m0 k z‖ ≤
      τ * (τ * (R ^ 2 + C0)) := by
    have h := congrArg norm key
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0] at h
    rw [h]
    calc _ ≤ ‖(Complex.exp (-Complex.I * τ * z) - 1 - (-Complex.I * τ * z)) • (1 : M)‖ +
          ‖rootTick a m0 k τ - (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k))‖ :=
          norm_sub_le _ _
      _ ≤ R ^ 2 * τ ^ 2 + C0 * τ ^ 2 :=
          add_le_add (by rw [norm_smul, norm_one, mul_one]; exact hexp') hT
      _ = τ * (τ * (R ^ 2 + C0)) := by ring
  have := le_of_mul_le_mul_left hnorm hτ0
  linarith

/-- **The Euclidean limit:** at `z = −ik₀` the lattice kernel tends to `−k₀ + iH`. -/
theorem euclidean_limit (a : Fin 3 → ℝ) (m0 : ℝ) (R : ℝ) :
    ∃ C : ℝ, ∀ (k : Fin 3 → ℝ) (k0 : ℝ) {τ : ℝ}, 0 < τ → τ ≤ 1 → |k0| ≤ R → τ * R ≤ 1 →
      ‖euclideanKernel a m0 k τ (-(Complex.I * k0)) -
          ((-(k0 : ℂ)) • (1 : M) + Complex.I • WilsonRoots.hamiltonian a m0 k)‖ ≤ C * τ := by
  obtain ⟨C, hC⟩ := kernel_limit a m0 R
  refine ⟨C, fun k k0 τ h0 h1 hk hR => ?_⟩
  rw [← euclidean_point]
  refine hC k _ h0 h1 ?_ hR
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hk

/-! ## Unitarity and invertibility -/

lemma character_star (d : Datum) (k : Fin 3 → ℝ) : character d k * star (character d k) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', character_norm]
  norm_num

/-- Every root symbol squares to one. -/
lemma symbol_sq (k : Fin 3 → ℝ) (r : AlignedRootWalk.Root) : symbol k r * symbol k r = 1 := by
  unfold symbol
  rw [RootLinkSymbol.square _ (link_relations r).1 _ (character_star _ _), (link_relations r).2]

lemma factor_unitary (a k : Fin 3 → ℝ) (τ : ℝ) (r : AlignedRootWalk.Root) :
    factor a k τ r ∈ unitary M := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  exact E8Action.ConfinedCarrier.axisStep_unitary' _
    (by unfold symbol; exact RootLinkSymbol.hermitian _ _) (by rw [symbol_sq, one_mul]) _

lemma onsite_hermitian (m0 : ℝ) : (onsite m0).IsHermitian := by
  have e : onsite m0 = ConcreteFermion.hamiltonian 0 (-m0) := by
    simp [onsite, ConcreteFermion.hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum]
  rw [e]
  exact ConcreteFermion.hamiltonian_hermitian 0 (-m0)

/-- **The root tick is unitary.** -/
lemma rootTick_unitary (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (τ : ℝ) :
    rootTick a m0 k τ ∈ unitary M := by
  have hw : ∀ l : List AlignedRootWalk.Root, (l.map (factor a k τ)).prod ∈ unitary M := by
    intro l
    refine list_prod_mem fun x hx => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact factor_unitary a k τ r
  exact mul_mem (mul_mem (hw _) (WallCoin.exp_unitary (onsite m0) (onsite_hermitian m0) τ)) (hw _)

/-- **The lattice kernel is invertible at every Euclidean frequency `k₀ ≠ 0`.** -/
theorem kernel_isUnit (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) {τ : ℝ} (hτ : 0 < τ) {k0 : ℝ}
    (hk0 : k0 ≠ 0) : IsUnit (euclideanKernel a m0 k τ (-(Complex.I * k0))) := by
  have hU : (rootTick a m0 k τ)ᴴ * rootTick a m0 k τ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (rootTick_unitary a m0 k τ)
  have he : Complex.exp (-Complex.I * τ * -(Complex.I * k0)) = (Real.exp (-(τ * k0)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((τ : ℂ) * k0) * Complex.I_sq
  have hne : star (Complex.exp (-Complex.I * τ * -(Complex.I * k0))) *
      Complex.exp (-Complex.I * τ * -(Complex.I * k0)) ≠ 1 := by
    rw [he, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    intro h
    have h' : Real.exp (-(τ * k0) + -(τ * k0)) = 1 := by exact_mod_cast h
    rw [Real.exp_eq_one_iff] at h'
    have : τ * k0 = 0 := by linarith
    exact mul_ne_zero hτ.ne' hk0 this
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set e := Complex.exp (-Complex.I * τ * -(Complex.I * k0)) with he_def
  have h1 : rootTick a m0 k τ *ᵥ v = e • v := by
    unfold euclideanKernel at hKv
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hKv
    have h0 := (smul_eq_zero.mp hKv).resolve_left (one_div_pos.mpr hτ).ne'
    exact (sub_eq_zero.mp h0).symm
  have h2 : star (rootTick a m0 k τ *ᵥ v) ⬝ᵥ (rootTick a m0 k τ *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  rw [h1, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at h2
  have hvv : star v ⬝ᵥ v ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  apply hne
  have h3 : (star e * e - 1) * (star v ⬝ᵥ v) = 0 := by linear_combination h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hvv)

end ParticleSubstrate.RootPropagator
