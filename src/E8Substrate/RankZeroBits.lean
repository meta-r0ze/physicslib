import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import E8Substrate.RankEight
import E8Substrate.E8Unique
import E8Substrate.Postulates

/-!
# Zero-bit rank selection: one lattice class at rank

`D₁₆⁺` is constructed explicitly and separated from `E₈ ⊕ E₈` by the
invariant that norm-two vectors span the lattice: they do for `E₈ ⊕ E₈`
and not for `D₁₆⁺`. Adding copies of `E₈` gives two geometric classes at
every rank `8k`, `k ≥ 2`. Hence `OneClassAtRank` selects rank eight and
`E₈` without a least-rank exposure premise.
-/

open Matrix

lemma posDef_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_zero]
    have hAs := hA.isHermitian
    have hDs := hD.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hAs hDs
    rw [hAs, hDs]
  · intro x hx
    have hxstar : star x = x := by ext i; simp
    rw [hxstar]
    have hsplit : x ⬝ᵥ ((Matrix.fromBlocks A 0 0 D) *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type]
    rw [hsplit]
    have hposA : ∀ (z : α → ℝ), z ≠ 0 → 0 < z ⬝ᵥ (A *ᵥ z) := by
      intro z hz
      have h := hA.dotProduct_mulVec_pos hz
      have hzstar : star z = z := by ext i; simp
      rwa [hzstar] at h
    have hposD : ∀ (z : β → ℝ), z ≠ 0 → 0 < z ⬝ᵥ (D *ᵥ z) := by
      intro z hz
      have h := hD.dotProduct_mulVec_pos hz
      have hzstar : star z = z := by ext i; simp
      rwa [hzstar] at h
    have hnonneg : ∀ (z : α → ℝ), 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
      intro z; by_cases hz : z = 0
      · simp [hz]
      · exact (hposA z hz).le
    have hnonneg' : ∀ (z : β → ℝ), 0 ≤ z ⬝ᵥ (D *ᵥ z) := by
      intro z; by_cases hz : z = 0
      · simp [hz]
      · exact (hposD z hz).le
    by_cases h1 : x ∘ Sum.inl = 0
    · have h2 : x ∘ Sum.inr ≠ 0 := by
        intro h2; apply hx; ext i
        cases i with
        | inl a => exact congrFun h1 a
        | inr b => exact congrFun h2 b
      have := hposD _ h2
      linarith [hnonneg (x ∘ Sum.inl)]
    · have := hposA _ h1
      linarith [hnonneg' (x ∘ Sum.inr)]



namespace E8Substrate.RankZeroBits

/-! ### Generic quadratic forms -/

def quad {α : Type*} [Fintype α] (A : Matrix α α ℤ) (x : α → ℤ) : ℤ :=
  x ⬝ᵥ (A *ᵥ x)

lemma quad_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℤ) (x : β → ℤ) :
    quad (Matrix.reindex e e A) x = quad A (x ∘ e) := by
  unfold quad
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  exact dotProduct_comp_equiv_symm x (A *ᵥ (x ∘ e)) e

lemma quad_cast {α : Type*} [Fintype α] (A : Matrix α α ℤ) (x : α → ℤ) :
    ((quad A x : ℤ) : ℝ) =
      (fun i => (x i : ℝ)) ⬝ᵥ
        ((A.map (Int.castRingHom ℝ)) *ᵥ (fun i => (x i : ℝ))) := by
  have hmv : (A.map (Int.castRingHom ℝ)) *ᵥ (fun i => (x i : ℝ)) =
      fun i => ((A *ᵥ x) i : ℝ) := by
    ext i
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) A x i).symm
  rw [hmv]
  dsimp [quad, dotProduct]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul]

lemma quad_pos_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℤ} (hA : (A.map (Int.castRingHom ℝ)).PosDef)
    {x : α → ℤ} (hx : x ≠ 0) : 0 < quad A x := by
  have hcast : (fun i => (x i : ℝ)) ≠ 0 := by
    intro h
    apply hx
    ext i
    have hi : (x i : ℝ) = (0 : ℤ) := by simpa using congrFun h i
    exact Int.cast_injective hi
  have hpos := hA.dotProduct_mulVec_pos hcast
  have hstar : star (fun i => (x i : ℝ)) = fun i => (x i : ℝ) := by
    ext i; simp
  rw [hstar] at hpos
  have hq := quad_cast A x
  -- cast positivity to integral positivity
  have hq' : (0 : ℝ) < ((quad A x : ℤ) : ℝ) := by
    rw [hq]; exact hpos
  exact_mod_cast hq'

lemma transpose_eq_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℤ} (hA : (A.map (Int.castRingHom ℝ)).PosDef) : Aᵀ = A := by
  ext i j
  have hh := hA.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hcast : ((A j i : ℤ) : ℝ) = ((A i j : ℤ) : ℝ) := by
    have := congrFun (congrFun hh i) j
    simpa [Matrix.transpose_apply, Matrix.map_apply] using this
  exact Int.cast_injective hcast

lemma even_quad_fin : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ),
    Aᵀ = A → (∀ i, Even (A i i)) → ∀ z : Fin n → ℤ, Even (z ⬝ᵥ (A *ᵥ z)) := by
  intro n
  induction n with
  | zero =>
      intro A hs hd z
      exact ⟨0, by simp [dotProduct, mulVec]⟩
  | succ n ih =>
      intro A hs hd z
      let x0 : ℤ := z 0
      let y : Fin n → ℤ := Fin.tail z
      let tail : Matrix (Fin n) (Fin n) ℤ := A.submatrix Fin.succ Fin.succ
      have hz : z = Fin.cons x0 y := by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [x0, y, Fin.tail]
      have htail_symm : tailᵀ = tail := by
        ext i j
        simpa [tail] using (congrFun (congrFun hs (Fin.succ j)) (Fin.succ i)).symm
      have htail_diag : ∀ i, Even (tail i i) := fun i => hd (Fin.succ i)
      have htail := ih tail htail_symm htail_diag y
      have hA00 : Even (A 0 0) := hd 0
      have hq : z ⬝ᵥ (A *ᵥ z) =
          A 0 0 * x0 * x0 + 2 * x0 * (∑ j : Fin n, A 0 (Fin.succ j) * y j) +
            y ⬝ᵥ (tail *ᵥ y) := by
        rw [hz]
        simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          tail, submatrix_apply]
        have h0 : ∀ i : Fin n, A (Fin.succ i) 0 = A 0 (Fin.succ i) := fun i => by
          simpa using (congrFun (congrFun hs (Fin.succ i)) 0).symm
        simp_rw [h0]
        ring_nf
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
        have hsum : (∑ x : Fin n, x0 * (Fin.tail z) x * A 0 (Fin.succ x)) =
            ∑ x : Fin n, x0 * A 0 (Fin.succ x) * y x := by
          exact Finset.sum_congr rfl fun x _ => by simp [y]; ring
        rw [hsum]
        ring_nf
      rw [hq]
      obtain ⟨k, hk⟩ := hA00
      obtain ⟨l, hl⟩ := htail
      refine ⟨k * x0 * x0 + x0 * (∑ j : Fin n, A 0 (Fin.succ j) * y j) + l, ?_⟩
      rw [hk, hl]; ring

lemma even_quad_of_diag_even {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (hs : Aᵀ = A) (hd : ∀ i, Even (A i i)) (z : α → ℤ) :
    Even (z ⬝ᵥ (A *ᵥ z)) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let B : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℤ := Matrix.reindex e e A
  have hBs : Bᵀ = B := by
    ext i j
    have hA : A (e.symm i) (e.symm j) = A (e.symm j) (e.symm i) := by
      have := congrFun (congrFun hs (e.symm i)) (e.symm j)
      simpa using this.symm
    simp [B, Matrix.reindex_apply, hA]
  have hBd : ∀ i, Even (B i i) := fun i => by
    simpa [B, Matrix.reindex_apply] using hd (e.symm i)
  let y : Fin (Fintype.card α) → ℤ := fun i => z (e.symm i)
  have h := even_quad_fin B hBs hBd y
  have hye : y ∘ e = z := by
    ext a; simp [y]
  have hqr : quad (Matrix.reindex e e A) y = quad A (y ∘ e) := quad_reindex e A y
  rw [hye] at hqr
  have h' : Even (quad (Matrix.reindex e e A) y) := h
  rwa [hqr] at h'


/-! ### The invariant "norm-2 vectors span the lattice" -/

def rootSpan {α : Type*} [Fintype α] (A : Matrix α α ℤ) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ {x : α → ℤ | quad A x = 2}

def rootsSpanTop {α : Type*} [Fintype α] (A : Matrix α α ℤ) : Prop :=
  rootSpan A = ⊤

lemma quad_congr {α : Type*} [Fintype α] [DecidableEq α]
    (P A : Matrix α α ℤ) (x : α → ℤ) :
    x ⬝ᵥ ((Pᵀ * A * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
  have h1 : ((Pᵀ * A * P) *ᵥ x) = Pᵀ *ᵥ (A *ᵥ (P *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec]
  simp [Matrix.vecMul_transpose]

lemma rootsSpanTop_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℤ}
    (P : Matrix α α ℤ) (hP : IsUnit P.det) (hB : Pᵀ * A * P = B) :
    rootsSpanTop A ↔ rootsSpanTop B := by
  let e : (α → ℤ) ≃ₗ[ℤ] (α → ℤ) :=
  { toFun := fun x => P *ᵥ x
    invFun := fun x => P⁻¹ *ᵥ x
    map_add' := by intro x y; simp [Matrix.mulVec_add]
    map_smul' := by intro a x; rw [Matrix.mulVec_smul]; simp
    left_inv := by
      intro x
      change P⁻¹ *ᵥ (P *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
    right_inv := by
      intro x
      change P *ᵥ (P⁻¹ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec] }
  have hQ : ∀ x, quad B x = quad A (e x) := by
    intro x
    dsimp [quad, e]
    rw [← hB, quad_congr]
  have hroot : (fun x => e x) '' {x : α → ℤ | quad B x = 2} =
      {y : α → ℤ | quad A y = 2} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change quad A (e x) = 2
      rw [← hQ]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, ?_⟩
      · have h := hQ (e.symm y)
        have hey : e (e.symm y) = y := e.apply_symm_apply y
        rw [hey] at h
        change quad B (e.symm y) = 2
        rw [h, hy]
      · exact e.apply_symm_apply y
  have hmap : Submodule.map e.toLinearMap (rootSpan B) = rootSpan A := by
    rw [rootSpan, rootSpan, Submodule.map_span]
    exact congrArg (Submodule.span ℤ) hroot
  constructor
  · intro hA
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : e x ∈ rootSpan A := by rw [hA]; trivial
    rw [← hmap, Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := e.injective hyx
    simpa [this] using hy
  · intro hB
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ rootSpan B := by rw [hB]; trivial
    rw [← hmap]
    exact Submodule.mem_map_of_mem hx

lemma rootsSpanTop_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℤ) :
    rootsSpanTop (Matrix.reindex e e A) ↔ rootsSpanTop A := by
  let f : (β → ℤ) ≃ₗ[ℤ] (α → ℤ) :=
  { toFun := fun x => x ∘ e
    invFun := fun y => y ∘ e.symm
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    left_inv := by intro x; ext j; simp
    right_inv := by intro y; ext i; simp }
  have hQ : ∀ x, quad (Matrix.reindex e e A) x = quad A (f x) := by
    intro x
    exact quad_reindex e A x
  have hroot : (fun x => f x) '' {x : β → ℤ | quad (Matrix.reindex e e A) x = 2} =
      {y : α → ℤ | quad A y = 2} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change quad A (f x) = 2
      rw [← hQ]
      exact hx
    · intro hy
      refine ⟨f.symm y, ?_, ?_⟩
      · have h := hQ (f.symm y)
        have hey : f (f.symm y) = y := f.apply_symm_apply y
        rw [hey] at h
        change quad (Matrix.reindex e e A) (f.symm y) = 2
        rw [h, hy]
      · exact f.apply_symm_apply y
  have hmap : Submodule.map f.toLinearMap (rootSpan (Matrix.reindex e e A)) = rootSpan A := by
    rw [rootSpan, rootSpan, Submodule.map_span]
    exact congrArg (Submodule.span ℤ) hroot
  constructor
  · intro hB
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    have hx : x ∈ rootSpan (Matrix.reindex e e A) := by rw [hB]; trivial
    rw [← hmap]
    exact Submodule.mem_map_of_mem hx
  · intro hA
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : f x ∈ rootSpan A := by rw [hA]; trivial
    rw [← hmap, Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyx' : y = x := f.injective hyx
    simpa [hyx'] using hy

/-! ### Good matrices and geometric predicate -/

def GoodMat {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) : Prop :=
  (A.map (Int.castRingHom ℝ)).PosDef ∧ (∀ i, Even (A i i)) ∧ IsUnit A.det

def GeomMat {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) : Prop :=
  (A.map (Int.castRingHom ℝ)).PosDef ∧ (∀ z, Even (quad A z)) ∧
    IsUnit A.det ∧ 0 < Fintype.card α

lemma even_of_good {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℤ}
    (h : GoodMat A) : ∀ z, Even (quad A z) :=
  even_quad_of_diag_even A (transpose_eq_of_posDef h.1) h.2.1

lemma geomMat_of_good {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℤ}
    (h : GoodMat A) (hcard : 0 < Fintype.card α) : GeomMat A :=
  ⟨h.1, even_of_good h, h.2.2, hcard⟩

lemma goodMat_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℤ}
    (h : GoodMat A) : GoodMat (Matrix.reindex e e A) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (Matrix.reindex e e A).map (Int.castRingHom ℝ) =
        (A.map (Int.castRingHom ℝ)).submatrix e.symm e.symm := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.map_apply]
    rw [hsub]
    exact h.1.submatrix e.symm.injective
  · intro i
    simpa [Matrix.reindex_apply] using h.2.1 (e.symm i)
  · have hdet : (Matrix.reindex e e A).det = A.det := Matrix.det_reindex_self e A
    rw [hdet]
    exact h.2.2

lemma geomMat_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℤ}
    (h : GeomMat A) : GeomMat (Matrix.reindex e e A) := by
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : (Matrix.reindex e e A).map (Int.castRingHom ℝ) =
        (A.map (Int.castRingHom ℝ)).submatrix e.symm e.symm := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.map_apply]
    rw [hsub]
    exact h.1.submatrix e.symm.injective
  · intro z
    rw [quad_reindex]
    exact h.2.1 (z ∘ e)
  · have hdet : (Matrix.reindex e e A).det = A.det := Matrix.det_reindex_self e A
    rw [hdet]
    exact h.2.2.1
  · simpa [hcard] using h.2.2.2

lemma goodMat_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℤ} {D : Matrix β β ℤ}
    (hA : GoodMat A) (hD : GoodMat D) :
    GoodMat (Matrix.fromBlocks A 0 0 D) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmap : (Matrix.fromBlocks A 0 0 D).map (Int.castRingHom ℝ) =
        Matrix.fromBlocks (A.map (Int.castRingHom ℝ)) 0 0 (D.map (Int.castRingHom ℝ)) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks]
    rw [hmap]
    exact posDef_fromBlocks_diag hA.1 hD.1
  · intro i
    cases i with
    | inl i => simpa [Matrix.fromBlocks] using hA.2.1 i
    | inr i => simpa [Matrix.fromBlocks] using hD.2.1 i
  · rw [Matrix.det_fromBlocks_zero₂₁]
    exact hA.2.2.mul hD.2.2

lemma goodMat_blockDiagonal {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (A : Matrix α α ℤ) (hA : GoodMat A) :
    GoodMat (Matrix.blockDiagonal fun _ : ι => (A : Matrix α α ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmap : (Matrix.blockDiagonal (fun _ : ι => A)).map (Int.castRingHom ℝ) =
        Matrix.blockDiagonal (fun _ : ι => A.map (Int.castRingHom ℝ)) := by
      ext i j
      simp [Matrix.blockDiagonal_apply]
    rw [hmap]
    have hk := Matrix.PosDef.kronecker (n := α) (m := ι) hA.1 (Matrix.PosDef.one (R := ℝ))
    simpa [Matrix.kronecker_one] using hk
  · intro i
    -- i has type α × ι
    rcases i with ⟨a, t⟩
    simpa [Matrix.blockDiagonal_apply] using hA.2.1 a
  · rw [Matrix.det_blockDiagonal]
    rw [IsUnit.prod_univ_iff]
    intro t
    exact hA.2.2


/-- Gram matrix of the even unimodular rank-16 lattice `D₁₆⁺`, in a basis consisting
of `(1/2,…,1/2)` and signed root coordinates. The positive-definite inverse is
`d16Ainv`; the det is a unit. -/
def d16A : Matrix (Fin 16) (Fin 16) ℤ := ![
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2]
]

def d16Ainv : Matrix (Fin 16) (Fin 16) ℤ := ![
  ![4, -2, -4, -6, -8, -10, -12, -14, -16, -18, -20, -22, -24, -26, -13, -15],
  ![-2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7, 8],
  ![-4, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 14, 16],
  ![-6, 4, 8, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 21, 24],
  ![-8, 5, 10, 15, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 28, 32],
  ![-10, 6, 12, 18, 24, 30, 35, 40, 45, 50, 55, 60, 65, 70, 35, 40],
  ![-12, 7, 14, 21, 28, 35, 42, 48, 54, 60, 66, 72, 78, 84, 42, 48],
  ![-14, 8, 16, 24, 32, 40, 48, 56, 63, 70, 77, 84, 91, 98, 49, 56],
  ![-16, 9, 18, 27, 36, 45, 54, 63, 72, 80, 88, 96, 104, 112, 56, 64],
  ![-18, 10, 20, 30, 40, 50, 60, 70, 80, 90, 99, 108, 117, 126, 63, 72],
  ![-20, 11, 22, 33, 44, 55, 66, 77, 88, 99, 110, 120, 130, 140, 70, 80],
  ![-22, 12, 24, 36, 48, 60, 72, 84, 96, 108, 120, 132, 143, 154, 77, 88],
  ![-24, 13, 26, 39, 52, 65, 78, 91, 104, 117, 130, 143, 156, 168, 84, 96],
  ![-26, 14, 28, 42, 56, 70, 84, 98, 112, 126, 140, 154, 168, 182, 91, 104],
  ![-13, 7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 46, 52],
  ![-15, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 52, 60]
]

def d16P : Matrix (Fin 16) (Fin 16) ℤ := ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2]
]

def d16Q : Matrix (Fin 16) (Fin 16) ℤ := ![
  ![4, -2, -4, -6, -8, -10, -12, -14, -16, -18, -20, -22, -24, -26, -13, -15],
  ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
]


lemma d16_mul_inv : d16A * d16Ainv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
lemma d16P_mul_Q : d16P * d16Q = (4 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
lemma d16P_mul_transpose : d16P * d16Pᵀ = (4 : ℤ) • d16A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
lemma d16_symm : d16Aᵀ = d16A := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
lemma d16_diag_even : ∀ i : Fin 16, Even (d16A i i) := by
  intro i; fin_cases i <;> decide +kernel

lemma dot_mulVec_transpose_self {R : Type*} [CommSemiring R] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ ((P * Pᵀ) *ᵥ x) := by
  have hleft : Pᵀ *ᵥ x = x ᵥ* P := by
    simpa using (Matrix.vecMul_transpose Pᵀ x).symm
  have hvec : x ᵥ* (P * Pᵀ) = (P * Pᵀ) *ᵥ x := by
    simpa using Matrix.vecMul_transpose (P * Pᵀ)ᵀ x
  calc
    (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) = (x ᵥ* P) ⬝ᵥ (Pᵀ *ᵥ x) := by rw [hleft]
    _ = ((x ᵥ* P) ᵥ* Pᵀ) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* (P * Pᵀ)) ⬝ᵥ x := by rw [Matrix.vecMul_vecMul]
    _ = ((P * Pᵀ) *ᵥ x) ⬝ᵥ x := by rw [hvec]
    _ = x ⬝ᵥ ((P * Pᵀ) *ᵥ x) := dotProduct_comm _ _

lemma d16P_mul_Q_R :
    (d16P.map (Int.castRingHom ℝ)) * (d16Q.map (Int.castRingHom ℝ)) =
      (4 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℝ)) d16P_mul_Q
  rw [Matrix.map_mul] at h
  have hcast : ((4 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)).map (Int.castRingHom ℝ) =
      (4 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  rw [hcast] at h
  exact h
lemma d16P_mul_transpose_R :
    (d16P.map (Int.castRingHom ℝ)) * (d16P.map (Int.castRingHom ℝ))ᵀ =
      (4 : ℝ) • (d16A.map (Int.castRingHom ℝ)) := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℝ)) d16P_mul_transpose
  rw [Matrix.map_mul, Matrix.transpose_map] at h
  have hcast : ((4 : ℤ) • d16A).map (Int.castRingHom ℝ) =
      (4 : ℝ) • (d16A.map (Int.castRingHom ℝ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply]
    norm_num
  rw [hcast] at h
  exact h

lemma d16A_pos : (d16A.map (Int.castRingHom ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have ht : (d16A.map (Int.castRingHom ℝ))ᵀ = d16Aᵀ.map (Int.castRingHom ℝ) := by
      rw [Matrix.transpose_map]
    rw [ht, d16_symm]
  · intro x hx
    have hleft : (d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have hQP := congrArg Matrix.transpose d16P_mul_Q_R
      have hQP' : (d16Q.map (Int.castRingHom ℝ))ᵀ *
          (d16P.map (Int.castRingHom ℝ))ᵀ =
          (4 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
        simpa [Matrix.transpose_mul] using hQP
      have h4 : (4 : ℝ) • x = 0 := by
        calc (4 : ℝ) • x = ((4 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) *ᵥ x := by rw [Matrix.smul_mulVec]; simp
          _ = ((d16Q.map (Int.castRingHom ℝ))ᵀ *
                (d16P.map (Int.castRingHom ℝ))ᵀ) *ᵥ x := by rw [hQP']
          _ = (d16Q.map (Int.castRingHom ℝ))ᵀ *ᵥ
                ((d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
    have hdot : ((d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x) ⬝ᵥ
        ((d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x) =
        (4 : ℝ) * (x ⬝ᵥ ((d16A.map (Int.castRingHom ℝ)) *ᵥ x)) := by
      rw [dot_mulVec_transpose_self]
      rw [d16P_mul_transpose_R]
      rw [Matrix.smul_mulVec]
      simp [dotProduct_smul]
    have hpos : 0 < ((d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x) ⬝ᵥ
        ((d16P.map (Int.castRingHom ℝ))ᵀ *ᵥ x) := by
      simpa [star_trivial] using E8Substrate.RankEight.dot_self_pos hleft
    rw [hdot] at hpos
    have hpos' : 0 < x ⬝ᵥ ((d16A.map (Int.castRingHom ℝ)) *ᵥ x) := by linarith
    simpa [star_trivial] using hpos' 

lemma int_one_le_sq_of_odd {a : ℤ} (h : Odd a) : 1 ≤ a ^ 2 := by
  rcases h with ⟨k, rfl⟩
  have hk : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with hk | hk
    · exact mul_nonneg hk (by omega)
    · have : k + 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) this
  nlinarith [sq_nonneg k]

def d16Pmod : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

lemma d16P_mod : d16P.map (Int.castRingHom (ZMod 2)) = d16Pmod := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma d16P_transpose_mulVec_parity (z : Fin 16 → ℤ) (j : Fin 16) :
    (((d16Pᵀ *ᵥ z) j : ℤ) : ZMod 2) = ((z 0 : ℤ) : ZMod 2) := by
  have hcast : ∀ k, (((d16Pᵀ *ᵥ z) k : ℤ) : ZMod 2) =
      ((d16P.map (Int.castRingHom (ZMod 2)))ᵀ *ᵥ
        (fun i => ((z i : ℤ) : ZMod 2))) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [hcast j, d16P_mod]
  simp only [d16Pmod, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin 16)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h0
    simp at h0

lemma d16_root_coord_even (z : Fin 16 → ℤ) (hz : z ⬝ᵥ (d16A *ᵥ z) = 2) : Even (z 0) := by
  by_contra h0
  have hzmod : ((z 0 : ℤ) : ZMod 2) = 1 := by
    have hne : ((z 0 : ℤ) : ZMod 2) ≠ 0 := by
      intro hzero
      exact h0 (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero))
    have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact (hcases _).resolve_left hne
  have hoddP : ∀ j : Fin 16, Odd ((d16Pᵀ *ᵥ z) j) := by
    intro j
    apply Int.not_even_iff_odd.mp
    intro he
    have hzero : (((d16Pᵀ *ᵥ z) j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp he)
    rw [d16P_transpose_mulVec_parity z j, hzmod] at hzero
    norm_num at hzero
  have hsq_id : 4 * (z ⬝ᵥ (d16A *ᵥ z)) =
      ∑ j : Fin 16, ((d16Pᵀ *ᵥ z) j) ^ 2 := by
    have h := dot_mulVec_transpose_self d16P z
    rw [d16P_mul_transpose] at h
    have hR : z ⬝ᵥ (((4 : ℤ) • d16A) *ᵥ z) =
        4 * (z ⬝ᵥ (d16A *ᵥ z)) := by
      rw [Matrix.smul_mulVec]
      rw [dotProduct_smul]
      simp
    rw [hR] at h
    rw [← h]
    simp only [dotProduct, pow_two]
  have hsum_ge : 16 ≤ ∑ j : Fin 16, ((d16Pᵀ *ᵥ z) j) ^ 2 := by
    calc
      16 = ∑ _j : Fin 16, (1 : ℤ) := by norm_num
      _ ≤ ∑ j : Fin 16, ((d16Pᵀ *ᵥ z) j) ^ 2 := by
        exact Finset.sum_le_sum fun j _ => int_one_le_sq_of_odd (hoddP j)
  rw [hz] at hsq_id
  norm_num at hsq_id
  omega
theorem d16_det_unit : IsUnit d16A.det := by
  apply isUnit_iff_dvd_one.mpr
  refine ⟨d16Ainv.det, ?_⟩
  rw [← Matrix.det_mul, d16_mul_inv, Matrix.det_one]

lemma d16_good : GoodMat d16A := ⟨d16A_pos, d16_diag_even, d16_det_unit⟩
lemma d16_geom : GeomMat d16A := geomMat_of_good d16_good (by simp)

/-- `D₁₆⁺` is positive definite. -/
lemma d16_posDef : (d16A.map (Int.castRingHom ℝ)).PosDef := d16A_pos

/-- `D₁₆⁺` is even. -/
lemma d16_even_quad (z : Fin 16 → ℤ) : Even (quad d16A z) :=
  even_of_good d16_good z

/-- `D₁₆⁺` is unimodular. -/
lemma d16_unimodular : IsUnit d16A.det := d16_det_unit


/-! ### E8 powers and mixed lattices -/

def e8Pow (r : ℕ) : Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) ℤ :=
  Matrix.blockDiagonal fun _ : Fin r => Lattices.gram

lemma e8_gram_diag_two (i : Fin 8) : Lattices.gram i i = 2 := by
  fin_cases i <;> decide +kernel

lemma e8_gram_diag_even (i : Fin 8) : Even (Lattices.gram i i) := by
  rw [e8_gram_diag_two]; exact even_two

lemma e8_base_good : GoodMat Lattices.gram :=
  ⟨RankEight.e8_even_unimodular.1, e8_gram_diag_even, Lattices.gram_unimodular⟩

lemma e8Pow_good (r : ℕ) : GoodMat (e8Pow r) := by
  have h := goodMat_blockDiagonal Lattices.gram e8_base_good (ι := Fin r)
  simpa [e8Pow] using h

lemma e8Pow_diag_two (r : ℕ) (i : Fin 8 × Fin r) : e8Pow r i i = 2 := by
  rcases i with ⟨a, t⟩
  simp [e8Pow, Matrix.blockDiagonal_apply, e8_gram_diag_two]

lemma rootsSpanTop_of_diag_two {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℤ} (hdiag : ∀ i, A i i = 2) : rootsSpanTop A := by
  apply Submodule.eq_top_iff'.mpr
  intro z
  have hrepr : z = ∑ i : α, z i • (Pi.single i (1 : ℤ) : α → ℤ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hbj : j ≠ b := fun h => hb h.symm
      simp [hbj]
    · intro h; simp at h
  have hroot : ∀ i : α, Pi.single i (1 : ℤ) ∈ rootSpan A := by
    intro i
    apply Submodule.subset_span
    show quad A (Pi.single i (1 : ℤ)) = 2
    dsimp [quad]
    rw [mulVec_single_one, single_dotProduct, one_mul]
    change A i i = 2
    exact hdiag i
  rw [hrepr]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hroot i)

lemma rootsSpanTop_e8Pow (r : ℕ) : rootsSpanTop (e8Pow r) :=
  rootsSpanTop_of_diag_two (e8Pow_diag_two r)

def d16E8 (k : ℕ) :
    Matrix (Fin 16 ⊕ (Fin 8 × Fin (k - 2))) (Fin 16 ⊕ (Fin 8 × Fin (k - 2))) ℤ :=
  Matrix.fromBlocks d16A (0 : Matrix (Fin 16) (Fin 8 × Fin (k - 2)) ℤ)
    (0 : Matrix (Fin 8 × Fin (k - 2)) (Fin 16) ℤ) (e8Pow (k - 2))

lemma d16E8_good (k : ℕ) : GoodMat (d16E8 k) :=
  goodMat_fromBlocks_diag d16_good (e8Pow_good (k - 2))

lemma card_d16E8 (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (Fin 16 ⊕ (Fin 8 × Fin (k - 2))) = 8 * k := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  omega

lemma d16E8_geom (k : ℕ) (hk : 2 ≤ k) : GeomMat (d16E8 k) := by
  apply geomMat_of_good (d16E8_good k)
  rw [card_d16E8 k hk]
  omega

lemma fromBlocks_quad {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℤ) (D : Matrix β β ℤ)
    (x : α ⊕ β → ℤ) :
    quad (Matrix.fromBlocks A 0 0 D) x =
      quad A (x ∘ Sum.inl) + quad D (x ∘ Sum.inr) := by
  dsimp [quad, dotProduct, Matrix.mulVec, Matrix.fromBlocks]
  simp [Fintype.sum_sum_type]

lemma d16E8_root_coord_even {k : ℕ} (x : Fin 16 ⊕ (Fin 8 × Fin (k - 2)) → ℤ)
    (hx : quad (d16E8 k) x = 2) : Even (x (Sum.inl 0)) := by
  set a : Fin 16 → ℤ := x ∘ Sum.inl
  set b : (Fin 8 × Fin (k - 2)) → ℤ := x ∘ Sum.inr
  have hq : quad (d16E8 k) x = quad d16A a + quad (e8Pow (k - 2)) b := by
    simpa [d16E8, a, b] using fromBlocks_quad d16A (e8Pow (k - 2)) x
  have hsum : quad d16A a + quad (e8Pow (k - 2)) b = 2 := by
    rw [← hq]; exact hx
  by_cases ha : a = 0
  · have : a 0 = 0 := by simp [a, ha]
    rw [show x (Sum.inl 0) = a 0 by rfl, this]
    exact ⟨0, by ring⟩
  · by_cases hb : b = 0
    · have hQA : quad d16A a = 2 := by
        have hq0 : quad (e8Pow (k - 2)) b = 0 := by simp [hb, quad]
        omega
      have he := d16_root_coord_even a hQA
      simpa [a] using he
    · have hAp := quad_pos_of_posDef d16_good.1 ha
      have hBp := quad_pos_of_posDef (e8Pow_good (k - 2)).1 hb
      obtain ⟨ma, hma⟩ := even_of_good d16_good a
      obtain ⟨mb, hmb⟩ := even_of_good (e8Pow_good (k - 2)) b
      rw [hma, hmb] at hsum
      omega

lemma d16E8_not_rootsSpanTop (k : ℕ) : ¬ rootsSpanTop (d16E8 k) := by
  intro htop
  let i : Fin 16 ⊕ (Fin 8 × Fin (k - 2)) := Sum.inl 0
  let f : (Fin 16 ⊕ (Fin 8 × Fin (k - 2)) → ℤ) →ₗ[ℤ] ZMod 2 :=
  { toFun := fun x => ((x i : ℤ) : ZMod 2)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }
  let E : Submodule ℤ (Fin 16 ⊕ (Fin 8 × Fin (k - 2)) → ℤ) := LinearMap.ker f
  have hmem : ∀ x, x ∈ E ↔ Even (x i) := by
    intro x
    change ((x i : ℤ) : ZMod 2) = 0 ↔ Even (x i)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.symm
  have hle : rootSpan (d16E8 k) ≤ E := by
    rw [rootSpan]
    refine Submodule.span_le.mpr ?_
    intro x hx
    change quad (d16E8 k) x = 2 at hx
    exact (hmem x).mpr (d16E8_root_coord_even x hx)
  let e : Fin 16 ⊕ (Fin 8 × Fin (k - 2)) → ℤ := Pi.single i (1 : ℤ)
  have he_mem : e ∈ rootSpan (d16E8 k) := by rw [htop]; trivial
  have heE : e ∈ E := hle he_mem
  have heven : Even (e i) := (hmem e).mp heE
  obtain ⟨m, hm⟩ := heven
  simp [e] at hm
  omega

/-! ### One class at its rank -/

def SameClass {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A : Matrix α α ℤ) (B : Matrix β β ℤ) : Prop :=
  ∃ e : α ≃ β, ∃ P : Matrix α α ℤ, IsUnit P.det ∧
    Matrix.reindex e e (Pᵀ * A * P) = B

lemma rootsSpanTop_sameClass {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℤ} {B : Matrix β β ℤ}
    (h : SameClass A B) : rootsSpanTop A ↔ rootsSpanTop B := by
  obtain ⟨e, P, hP, hEq⟩ := h
  rw [← hEq, rootsSpanTop_reindex]
  exact rootsSpanTop_congr P hP rfl

def OneClassAtRank (n : ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
    Fintype.card α = n → Fintype.card β = n →
      ∀ A : Matrix α α ℤ, GeomMat A → ∀ B : Matrix β β ℤ, GeomMat B → SameClass A B

lemma congr_transport8 (A B P Q : Matrix (Fin 8) (Fin 8) ℤ)
    (hQ : IsUnit Q.det)
    (hA : Pᵀ * A * P = Lattices.gram) (hB : Qᵀ * B * Q = Lattices.gram) :
    (P * Q⁻¹)ᵀ * A * (P * Q⁻¹) = B := by
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
  calc
    (P * Q⁻¹)ᵀ * A * (P * Q⁻¹) = (Q⁻¹)ᵀ * Pᵀ * A * P * Q⁻¹ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Q⁻¹)ᵀ * (Pᵀ * A * P) * Q⁻¹ := by
      simp [Matrix.mul_assoc]
    _ = (Q⁻¹)ᵀ * (Qᵀ * B * Q) * Q⁻¹ := by rw [hA, hB]
    _ = ((Q * Q⁻¹)ᵀ) * B * (Q * Q⁻¹) := by
      rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = B := by rw [hQinv]; simp

lemma oneClassAtRank_eight : OneClassAtRank 8 := by
  intro α β _ _ _ _ hα hβ A hA B hB
  classical
  let eα : α ≃ Fin 8 := Fintype.equivFinOfCardEq hα
  let eβ : β ≃ Fin 8 := Fintype.equivFinOfCardEq hβ
  let A8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.reindex eα eα A
  let B8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.reindex eβ eβ B
  have hA8 : GeomMat A8 := geomMat_reindex eα hA
  have hB8 : GeomMat B8 := geomMat_reindex eβ hB
  obtain ⟨QA, hQAdet, hQAgram⟩ :=
    E8Unique.e8_unique A8 hA8.1 hA8.2.1 hA8.2.2.1
  obtain ⟨QB, hQBdet, hQBgram⟩ :=
    E8Unique.e8_unique B8 hB8.1 hB8.2.1 hB8.2.2.1
  let Q : Matrix (Fin 8) (Fin 8) ℤ := QA * QB⁻¹
  have hQdet : IsUnit Q.det := by
    show IsUnit (QA * QB⁻¹).det
    rw [Matrix.det_mul]
    refine hQAdet.mul ?_
    have hprod := congrArg Matrix.det (Matrix.mul_nonsing_inv QB hQBdet)
    rw [Matrix.det_mul, Matrix.det_one] at hprod
    exact isUnit_of_mul_isUnit_right (by rw [hprod]; exact isUnit_one)
  let Rα : Matrix α α ℤ ≃+* Matrix (Fin 8) (Fin 8) ℤ :=
    Matrix.reindexRingEquiv ℤ eα
  let P : Matrix α α ℤ := Rα.symm Q
  have hPform : P = Matrix.reindex eα.symm eα.symm Q := by
    simp [P, Rα, Matrix.reindexRingEquiv]
  have hPdet : IsUnit P.det := by
    rw [hPform, Matrix.det_reindex_self]
    exact hQdet
  refine ⟨eα.trans eβ.symm, P, hPdet, ?_⟩
  have hQgram : Qᵀ * A8 * Q = B8 :=
    congr_transport8 A8 B8 QA QB hQBdet hQAgram hQBgram
  have hRα_transpose : ∀ M : Matrix α α ℤ,
      Rα (Mᵀ) = (Rα M)ᵀ := by
    intro M
    ext i j
    simp [Rα, Matrix.reindexRingEquiv, Matrix.reindex_apply, Matrix.transpose_apply]
  have hRα_A : Rα A = A8 := by
    simp [Rα, A8, Matrix.reindexRingEquiv]
  have hRα_P : Rα P = Q := Rα.apply_symm_apply Q
  have hRα_congr : Rα (Pᵀ * A * P) = B8 := by
    rw [map_mul, map_mul, hRα_transpose P, hRα_A, hRα_P, hQgram]
  let Rβ : Matrix β β ℤ ≃+* Matrix (Fin 8) (Fin 8) ℤ :=
    Matrix.reindexRingEquiv ℤ eβ
  have hRβ_B : Rβ B = B8 := by
    simp [Rβ, B8, Matrix.reindexRingEquiv]
  have hRe : Matrix.reindexRingEquiv ℤ (eα.trans eβ.symm) =
      Rα.trans Rβ.symm := by
    dsimp [Rα, Rβ]
  change Matrix.reindexRingEquiv ℤ (eα.trans eβ.symm) (Pᵀ * A * P) = B
  apply Rβ.injective
  rw [hRe]
  change Rβ (Rβ.symm (Rα (Pᵀ * A * P))) = Rβ B
  rw [Rβ.apply_symm_apply, hRα_congr, hRβ_B]


lemma e8Pow_geom (r : ℕ) (hr : 0 < r) : GeomMat (e8Pow r) := by
  apply geomMat_of_good (e8Pow_good r)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem not_oneClassAtRank_mul_eight (k : ℕ) (hk : 2 ≤ k) :
    ¬ OneClassAtRank (8 * k) := by
  intro h
  have hα : Fintype.card (Fin 8 × Fin k) = 8 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hβ := card_d16E8 k hk
  have hsc := h (Fin 8 × Fin k) (Fin 16 ⊕ (Fin 8 × Fin (k - 2))) hα hβ
      (e8Pow k) (e8Pow_geom k (by omega))
      (d16E8 k) (d16E8_geom k hk)
  have hiff := rootsSpanTop_sameClass hsc
  have hE : rootsSpanTop (e8Pow k) := rootsSpanTop_e8Pow k
  exact d16E8_not_rootsSpanTop k (hiff.mp hE)

lemma not_rootsSpanTop_of_coord_even {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℤ} (i : α)
    (hpar : ∀ x : α → ℤ, quad A x = 2 → Even (x i)) : ¬ rootsSpanTop A := by
  intro htop
  let f : (α → ℤ) →ₗ[ℤ] ZMod 2 :=
  { toFun := fun x => ((x i : ℤ) : ZMod 2)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }
  let E : Submodule ℤ (α → ℤ) := LinearMap.ker f
  have hmem : ∀ x, x ∈ E ↔ Even (x i) := by
    intro x
    change ((x i : ℤ) : ZMod 2) = 0 ↔ Even (x i)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.symm
  have hle : rootSpan A ≤ E := by
    rw [rootSpan]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact (hmem x).mpr (hpar x hx)
  let e : α → ℤ := Pi.single i (1 : ℤ)
  have he_mem : e ∈ rootSpan A := by rw [htop]; trivial
  have heE : e ∈ E := hle he_mem
  have heven : Even (e i) := (hmem e).mp heE
  obtain ⟨m, hm⟩ := heven
  simp [e] at hm
  omega

lemma d16_not_rootsSpanTop : ¬ rootsSpanTop d16A :=
  not_rootsSpanTop_of_coord_even (0 : Fin 16) (fun x hx => d16_root_coord_even x hx)

lemma blk_gram_diag_two (i : Fin 8 ⊕ Fin 8) : Postulates.blk Lattices.gram i i = 2 := by
  cases i with
  | inl a => simpa [Postulates.blk, Matrix.fromBlocks] using e8_gram_diag_two a
  | inr a => simpa [Postulates.blk, Matrix.fromBlocks] using e8_gram_diag_two a

lemma blk_gram_rootsSpanTop : rootsSpanTop (Postulates.blk Lattices.gram) :=
  rootsSpanTop_of_diag_two blk_gram_diag_two

lemma d16_not_sameClass_e8e8 :
    ¬ SameClass d16A (Postulates.blk Lattices.gram) := by
  intro h
  have hiff := rootsSpanTop_sameClass h
  exact d16_not_rootsSpanTop (hiff.mpr blk_gram_rootsSpanTop)


end E8Substrate.RankZeroBits
