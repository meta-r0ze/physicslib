import E8Substrate.Translation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The additive address structure and the integral quadratic cost (S1)

The substrate's state space is `ℤⁿ` carrying an integral symmetric quadratic cost. This module
**derives** that structure from additive-address premises instead of assuming it:

* `integer_coordinates`: a finitely generated, torsion-free additive group is `ℤⁿ` — the
  additive **discrete address structure**.
* `integer_gram_representation`: an integer-valued symmetric bilinear cost has an integral
  Gram representation `B x y = e x ⬝ᵥ (A *ᵥ e y)` — the **integral quadratic cost**.
* `finite_budget_gram`: finite cost sublevels force that Gram positive definite, i.e. Finiteness
  (`Geometric.finite`) is `A.PosDef`.

The remaining inputs are the algebraic premises themselves — an additive address group, finite
generation, torsion-freeness, and an integer symmetric bilinear cost. These are the "independently
specified vacuum constraints"; **given** them, the lattice and the quadratic cost are consequences,
not choices. That these premises are not forced by bare persistence alone is witnessed by the
weighted form `Σ (i+1) xᵢ²` on `ℤ^(∞)` (`weightedForm`, `weightedQ`): it has finite cost
sublevels (`weightedQ_finite_levels`, `weightedQ_finite_cost_levels`), is not finitely generated
(`finsupp_not_finite_generated`), fails bit-addressing (`weighted_not_bit_addressed`), and also
fails the common move-cost bound (`weighted_no_common_move_bound`).
-/

noncomputable section
namespace E8Substrate.Address
open Matrix

/-- **Finite generations + additive translations + no torsion ⇒ integer coordinates.** A finitely
generated, torsion-free additive group is a free `ℤ`-module, i.e. `ℤⁿ`. -/
theorem integer_coordinates (M : Type*) [AddCommGroup M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M] :
    ∃ n : ℕ, Nonempty (M ≃ₗ[ℤ] (Fin n → ℤ)) := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  exact ⟨n, ⟨b.equivFun⟩⟩

/-- **The integral quadratic cost.** An integer-valued symmetric bilinear cost on a finitely
generated, torsion-free additive address group has an integral Gram representation. -/
theorem integer_gram_representation (M : Type*) [AddCommGroup M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hs : ∀ x y, B x y = B y x) :
    ∃ n : ℕ, ∃ e : M ≃ₗ[ℤ] (Fin n → ℤ),
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        A.IsSymm ∧ ∀ x y, B x y = e x ⬝ᵥ (A *ᵥ e y) := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  refine ⟨n, b.equivFun, LinearMap.BilinForm.toMatrix b B, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hs (b j) (b i)
  · intro x y
    simpa only [Module.Basis.equivFun_apply] using
      LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B x y

/-- **Finiteness forces positive definiteness.** Finite cost sublevels make that Gram matrix
positive definite — the `Geometric.finite` postulate rewritten as `A.PosDef`. -/
theorem finite_budget_gram (M : Type*) [AddCommGroup M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hs : ∀ x y, B x y = B y x)
    (hf : ∀ c : ℤ, ({x : M | B x x ≤ c}).Finite) :
    ∃ n : ℕ, ∃ e : M ≃ₗ[ℤ] (Fin n → ℤ),
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        (A.map (Int.cast : ℤ → ℝ)).PosDef ∧
        ∀ x y, B x y = e x ⬝ᵥ (A *ᵥ e y) := by
  obtain ⟨n, e, A, hsym, he⟩ := integer_gram_representation M B hs
  refine ⟨n, e, A, ?_, he⟩
  apply (Translation.posDef_iff_finite_levels hsym).mpr
  intro c
  refine ((hf c).image e).subset ?_
  intro z hz
  refine ⟨e.symm z, ?_, by simp⟩
  change B (e.symm z) (e.symm z) ≤ c
  rw [he]
  simpa using hz

/-- **`ℤ^{(∞)}` is not finitely generated.** Correction (review 2026-12-21): the form `Σ xᵢ²` on the
finite-support group `ℤ^{(∞)}` (`ℕ →₀ ℤ`) does **not** have finite cost sublevels: every basis vector
`eᵢ` costs 1. So this group is not a witness that Finiteness fails to force finite generation. A
weighted form `Σ (i+1) xᵢ²` does have finite sublevels and is still not finitely generated, so the
statement "Finiteness alone does not force finite generation" survives with that form; but the
weighted form fails bit-addressing (`2Λ* ⊆ Λ`). This theorem proves only non-finite-generation.
See `E8Substrate.RequirementMap.S1_residual`. -/
theorem finsupp_not_finite_generated : ¬ Module.Finite ℤ (ℕ →₀ ℤ) := by
  intro h
  obtain ⟨s, hs⟩ := h.fg_top
  let T : Submodule ℤ (ℕ →₀ ℤ) :=
    { carrier := {x | x.support ⊆ s.biUnion Finsupp.support}
      zero_mem' := by simp
      add_mem' := fun hx hy =>
        (Finsupp.support_add (g₁ := _) (g₂ := _)).trans (Finset.union_subset hx hy)
      smul_mem' := fun a _ hx => (Finsupp.support_smul (b := a)).trans hx }
  have hle : (⊤ : Submodule ℤ (ℕ →₀ ℤ)) ≤ T := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    show x.support ⊆ s.biUnion Finsupp.support
    exact Finset.subset_biUnion_of_mem Finsupp.support hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k ∉ s.biUnion Finsupp.support := by
    by_contra hc
    push Not at hc
    exact (Set.infinite_univ (α := ℕ)) ((Finset.finite_toSet _).subset (fun k _ => hc k))
  exact hk ((hle Submodule.mem_top : (Finsupp.single k 1 : ℕ →₀ ℤ) ∈ T)
    (Finsupp.mem_support_iff.mpr (by simp)))

/-- Coordinate-sum `σ x = Σ xᵢ`, a `ℤ`-linear functional. -/
noncomputable def coordSum : (ℕ →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ : ℕ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **The infinite-rank even lattice** `D_∞ = {x ∈ ℤ^(∞) : Σ xᵢ even}`. -/
def DInf : Submodule ℤ (ℕ →₀ ℤ) :=
  Submodule.comap coordSum (Submodule.span ℤ ({2} : Set ℤ))

/-- **Bit-addressing holds for `D_∞`.** `2·x ∈ D_∞` for every ambient `x`, i.e. `2·(D_∞*) ⊆ D_∞`
(the ambient `ℤ^(∞)` is `D_∞*`, since the standard form on `ℤ^(∞) ⊆ ℓ²` is self-dual). -/
theorem two_smul_mem_DInf (x : ℕ →₀ ℤ) : (2 : ℤ) • x ∈ DInf := by
  change coordSum ((2 : ℤ) • x) ∈ Submodule.span ℤ ({2} : Set ℤ)
  rw [map_smul]
  exact Submodule.mem_span_singleton.mpr ⟨coordSum x, by simp [mul_comm]⟩

/-- `D_∞` has infinite rank (it contains `e₀ + e_k` for every `k`), so it is not finitely
generated. (Same support argument as `finsupp_not_finite_generated`.) -/
theorem DInf_not_finite : ¬ Module.Finite ℤ DInf := by
  intro h
  obtain ⟨s, hs⟩ := h.fg_top
  let U : Finset ℕ := s.biUnion fun g : DInf => (g : ℕ →₀ ℤ).support
  let T : Submodule ℤ (ℕ →₀ ℤ) :=
    { carrier := {x | x.support ⊆ U}
      zero_mem' := by simp
      add_mem' := fun hx hy =>
        (Finsupp.support_add (g₁ := _) (g₂ := _)).trans (Finset.union_subset hx hy)
      smul_mem' := fun a _ hx => (Finsupp.support_smul (b := a)).trans hx }
  have hspan : Submodule.span ℤ ((Submodule.subtype DInf) '' (s : Set DInf)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact Finset.subset_biUnion_of_mem (fun g : DInf => (g : ℕ →₀ ℤ).support) hg
  have hDInf_le : DInf ≤ T := by
    have heq : DInf = Submodule.span ℤ ((Submodule.subtype DInf) '' (s : Set DInf)) := by
      have hmap : (⊤ : Submodule ℤ DInf).map (Submodule.subtype DInf) = DInf :=
        Submodule.map_subtype_top DInf
      calc DInf = (⊤ : Submodule ℤ DInf).map (Submodule.subtype DInf) := hmap.symm
        _ = (Submodule.span ℤ (s : Set DInf)).map (Submodule.subtype DInf) := by rw [← hs]
        _ = Submodule.span ℤ ((Submodule.subtype DInf) '' (s : Set DInf)) :=
              Submodule.map_span _ _
    rw [heq]; exact hspan
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k ∉ U ∪ {0} := by
    by_contra hc
    push Not at hc
    exact (Set.infinite_univ (α := ℕ))
      ((Finset.finite_toSet (U ∪ {0})).subset (fun k _ => hc k))
  have hmemD : (Finsupp.single 0 1 + Finsupp.single k 1 : ℕ →₀ ℤ) ∈ DInf := by
    change coordSum (Finsupp.single 0 1 + Finsupp.single k 1) ∈ Submodule.span ℤ ({2} : Set ℤ)
    rw [map_add, show coordSum (Finsupp.single 0 (1 : ℤ)) = 1 by simp [coordSum],
      show coordSum (Finsupp.single k (1 : ℤ)) = 1 by simp [coordSum],
      show (1 : ℤ) + 1 = 2 by norm_num]
    exact Submodule.subset_span (Set.mem_singleton (2 : ℤ))
  have hk_supp : k ∈ (Finsupp.single 0 1 + Finsupp.single k 1 : ℕ →₀ ℤ).support :=
    Finsupp.mem_support_iff.mpr (by
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by rintro rfl; exact hk (by simp))]
      norm_num)
  exact hk (Finset.mem_union_left _ (hDInf_le hmemD hk_supp))

/-! ## Reverse witness: weighted form on `ℤ^(∞)`

The weighted form `Q(x) = Σ (i+1) xᵢ²` on `ℕ →₀ ℤ` has finite cost sublevels and is not
finitely generated, but it fails bit-addressing: the matrix condition `B(eᵢ,v) = 2δᵢⱼ` at index
`i = 2` would require `3 · v₂ = 2`, impossible over `ℤ`. It also fails the common finite move-cost
bound (`weighted_no_common_move_bound`), so it does not refute the bounded-move route
`RequirementMap.finite_generated_of_local_moves`. -/

/-- Weighted bilinear pairing `⟨x,y⟩ = Σ (i+1) xᵢ yᵢ` on `ℤ^(∞)`. -/
def weightedForm (x y : ℕ →₀ ℤ) : ℤ :=
  x.sum fun i a => (i + 1) * a * y i

/-- Weighted quadratic form `Σ (i+1) xᵢ²` on `ℤ^(∞)` as a natural number. -/
def weightedQ (x : ℕ →₀ ℤ) : ℕ :=
  x.sum fun i a => (i + 1) * a.natAbs ^ 2

theorem weightedForm_self (x : ℕ →₀ ℤ) :
    weightedForm x x = (weightedQ x : ℤ) := by
  rw [weightedForm, weightedQ, Finsupp.sum, Finsupp.sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [sq_abs]
  ring

theorem weightedQ_single (i : ℕ) (a : ℤ) :
    weightedQ (Finsupp.single i a) = (i + 1) * a.natAbs ^ 2 := by
  rw [weightedQ, Finsupp.sum_single_index]
  simp

/-- Each weighted term is bounded by the whole quadratic cost. -/
lemma weightedQ_term_le (x : ℕ →₀ ℤ) (i : ℕ) :
    (i + 1) * (x i).natAbs ^ 2 ≤ weightedQ x := by
  rw [weightedQ, Finsupp.sum]
  by_cases hi : x i = 0
  · simp [hi]
  · have hmem : i ∈ x.support := Finsupp.mem_support_iff.mpr hi
    exact Finset.single_le_sum (f := fun j => (j + 1) * (x j).natAbs ^ 2)
      (fun j _ => Nat.zero_le _) hmem

/-- A coordinate of a bounded weighted vector is bounded by the level. -/
lemma weightedQ_natAbs_le {x : ℕ →₀ ℤ} {N : ℕ} (hx : weightedQ x ≤ N) (i : ℕ) :
    (x i).natAbs ≤ N := by
  have hsq : (x i).natAbs ^ 2 ≤ weightedQ x := by
    have hle := weightedQ_term_le x i
    have h2 : (x i).natAbs ^ 2 ≤ (i + 1) * (x i).natAbs ^ 2 := by
      simpa using Nat.le_mul_of_pos_left ((x i).natAbs ^ 2) (Nat.succ_pos i)
    exact h2.trans hle
  by_cases hi : (x i).natAbs = 0
  · omega
  · have hpos : 0 < (x i).natAbs := Nat.pos_of_ne_zero hi
    have hk : (x i).natAbs ≤ (x i).natAbs ^ 2 := by
      simpa [pow_two, mul_comm] using Nat.le_mul_of_pos_left ((x i).natAbs) hpos
    exact hk.trans (hsq.trans hx)

/-- **Finite cost sublevels of the weighted form.** For every natural level `N`, only
finitely many `x : ℤ^(∞)` satisfy `Σ (i+1) xᵢ² ≤ N`. -/
theorem weightedQ_finite_levels (N : ℕ) :
    {x : ℕ →₀ ℤ | weightedQ x ≤ N}.Finite := by
  let B : Set (Fin (N + 1) → ℤ) :=
    Set.univ.pi fun _ => (Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ)
  have hB : B.Finite := by
    apply Set.Finite.pi
    intro _
    exact Finset.finite_toSet (Finset.Icc (-(N : ℤ)) (N : ℤ))
  let ext : (Fin (N + 1) → ℤ) → (ℕ →₀ ℤ) := fun f =>
    Finsupp.onFinset (Finset.range (N + 1))
      (fun i => if h : i < N + 1 then f ⟨i, h⟩ else 0)
      (by
        intro i hi
        by_contra hmem
        have hge : ¬ i < N + 1 := by
          simpa [Finset.mem_range] using hmem
        simp [hge] at hi)
  have hImg : (ext '' B).Finite := hB.image ext
  refine hImg.subset ?_
  rintro x hx
  have hxN : weightedQ x ≤ N := hx
  let f : Fin (N + 1) → ℤ := fun j => x j.val
  have hfB : f ∈ B := by
    simp only [B, Set.mem_pi, Set.mem_univ, forall_true_left]
    intro j
    have hk := weightedQ_natAbs_le hxN j.val
    have hkz : ((x j.val).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hk
    have hxabs := Int.natAbs_eq (x j.val)
    simp only [Finset.mem_coe, Finset.mem_Icc, f]
    rcases hxabs with h | h <;> omega
  refine ⟨f, hfB, ?_⟩
  ext i
  simp only [ext, Finsupp.onFinset_apply]
  by_cases hi : i < N + 1
  · rw [dite_eq_left hi]
  · rw [dite_eq_right hi]
    have hzero : x i = 0 := by
      by_contra hne
      have hterm : i + 1 ≤ weightedQ x := by
        have h1 : (i + 1) * (x i).natAbs ^ 2 ≤ weightedQ x := weightedQ_term_le x i
        have hpos : 1 ≤ (x i).natAbs ^ 2 := by
          have : 0 < (x i).natAbs := Int.natAbs_pos.mpr hne
          exact Nat.one_le_pow 2 _ this
        have hmul : i + 1 ≤ (i + 1) * (x i).natAbs ^ 2 := by
          simpa using Nat.mul_le_mul_left (i + 1) hpos
        exact hmul.trans h1
      omega
    exact hzero.symm

/-- Real-cost version of finite sublevels, matching the `PMRequirements.finiteness` shape. -/
theorem weightedQ_finite_cost_levels (c : ℝ) :
    {x : ℕ →₀ ℤ | (weightedQ x : ℝ) ≤ c}.Finite := by
  by_cases hc : c < 0
  · have hempty : {x : ℕ →₀ ℤ | (weightedQ x : ℝ) ≤ c} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hle : (weightedQ x : ℝ) ≤ c := hx
      have hnonneg : (0 : ℝ) ≤ (weightedQ x : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hempty]
    exact Set.finite_empty
  · push Not at hc
    obtain ⟨N, hN⟩ := exists_nat_gt c
    refine (weightedQ_finite_levels N).subset ?_
    intro x hx
    have hx' : (weightedQ x : ℝ) ≤ (N : ℝ) := le_trans hx (le_of_lt hN)
    exact_mod_cast hx'

/-- The weighted form's elementary moves `x ↦ x + eᵢ` have no common finite cost bound:
`Q(eᵢ) = i + 1` is unbounded. Thus this witness fails premise 1 of
`RequirementMap.finite_generated_of_local_moves`. -/
theorem weighted_no_common_move_bound :
    ¬ ∃ B : ℝ, ∀ i : ℕ, ((weightedQ (Finsupp.single i 1) : ℕ) : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨i, hi⟩ := exists_nat_gt B
  have hq : weightedQ (Finsupp.single i 1) = i + 1 := by
    rw [weightedQ_single]
    simp
  have hcost := hB i
  rw [hq] at hcost
  have hlt : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  linarith

/-- **The weighted lattice is not bit-addressed.** In the coordinate formulation of
`2Λ* ⊆ Λ` for the weighted form, each basis vector `eᵢ` would need a dual vector `v` with
`B(eⱼ, v) = 2 δᵢⱼ`. At `i = 2` this forces `3 · v₂ = 2`, impossible over `ℤ`. -/
theorem weighted_not_bit_addressed :
    ¬ ∀ i : ℕ, ∃ v : ℕ →₀ ℤ,
      weightedForm (Finsupp.single i 1) v = 2 ∧
      ∀ j : ℕ, j ≠ i → weightedForm (Finsupp.single j 1) v = 0 := by
  intro h
  obtain ⟨v, h2, -⟩ := h 2
  simp [weightedForm, Finsupp.sum_single_index] at h2
  omega


end E8Substrate.Address
