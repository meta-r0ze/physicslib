import E8Action.CarrierStatistics
import E8Action.ConcreteFermion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Two carriers sharing a mode are entangled

The entangled pair is not written in. It is what the exchange sign leaves.

1. A rest mode on one wall has two spin states (`ConcreteFermion.kernel_coordinates`). `spin` is the
   carrier's own direction matrices on them, and `spin_generator` matches them to its rotation.
2. Exchanging two carriers gives `-1` (**premise**: `CarrierStatistics`, exchange is a relative full
   turn). If their places are symmetric, the spins must carry the sign, and only the singlet does
   (`exchange_forces_singlet`, `shared_mode`).
3. Motion that does not act on spin keeps the singlet while the carriers separate (`move_pair`).

Then:

* `singlet_not_product`: the pair is entangled.
* `corr_along`: its spins are opposite along every axis, with correlation `-n·m`.
* `no_signalling`: for any joint state, no complete measurement of one carrier changes the weights of
  the other.
* `local_bound`, `chsh_eq`, `no_local_record`: answers fixed in advance reach at most `2`. The pair
  reaches `2√2`, so no shared record explains it.

Not covered: which substrate process separates a pair and reads each spin along a chosen axis.
-/

noncomputable section
namespace E8Action.Entanglement
open Matrix CarrierStatistics

/-! ## The carrier's two spin states -/

/-- A joint spin amplitude of two carriers. -/
abbrev State2 := Fin 2 → Fin 2 → ℂ

/-- Squared norm of a joint spin amplitude. -/
def normSq2 (ψ : State2) : ℝ := ∑ i, ∑ j, Complex.normSq (ψ i j)

/-- The two coordinates a rest mode occupies on the left wall (`ConcreteFermion.kernel_coordinates`). -/
def wall (i : Fin 2) : Fin 4 := Fin.castLE (by norm_num) i

/-- The carrier's direction matrices on those two coordinates. -/
def spin (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ConcreteFermion.alpha k (wall i) (wall j)

/-- The direction matrices never leave the wall, so `spin` loses nothing. -/
theorem wall_closed (k : Fin 3) (i : Fin 2) :
    ConcreteFermion.alpha k 2 (wall i) = 0 ∧ ConcreteFermion.alpha k 3 (wall i) = 0 := by
  fin_cases k <;> fin_cases i <;> simp [ConcreteFermion.alpha, wall]

private theorem spin_zero : spin 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, wall, ConcreteFermion.alpha]

private theorem spin_one : spin 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, wall, ConcreteFermion.alpha]

private theorem spin_two : spin 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, wall, ConcreteFermion.alpha]

/-- On the wall the third direction is the spin `-i α₀ α₁` that `CarrierStatistics` rotates by. -/
theorem spin_generator : (-Complex.I) • (spin 0 * spin 1) = spin 2 := by
  rw [spin_zero, spin_one, spin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The spin component along `n`. -/
def along (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ k, (n k : ℂ) • spin k

private theorem along_eq (n : Fin 3 → ℝ) :
    along n = !![(n 2 : ℂ), n 0 - n 1 * Complex.I; n 0 + n 1 * Complex.I, -n 2] := by
  rw [along, Fin.sum_univ_three, spin_zero, spin_one, spin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-! ## The exchange sign fixes the pair -/

/-- `1/√2`. -/
def rootHalf : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem rootHalf_sq : rootHalf * rootHalf = 1 / 2 := by
  unfold rootHalf
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem rootHalf_ne_zero : rootHalf ≠ 0 := fun h => by simpa [h] using rootHalf_sq

theorem rootHalf_normSq : Complex.normSq rootHalf = 1 / 2 := by
  unfold rootHalf
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The pair with opposite spins and an exchange sign, normalized. -/
def singlet : State2 := ![![0, rootHalf], ![-rootHalf, 0]]

theorem singlet_normalized : normSq2 singlet = 1 := by
  simp [normSq2, singlet, Fin.sum_univ_two, rootHalf_normSq]; norm_num

/-- **Two spins with the exchange sign have one state.** -/
theorem antisymmetric_iff (χ : State2) :
    swap χ = (-1 : ℂ) • χ ↔ ∃ c : ℂ, χ = c • singlet := by
  constructor
  · intro h
    have h10 : χ 1 0 = -χ 0 1 := by simpa [swap] using congrFun (congrFun h 0) 1
    refine ⟨χ 0 1 / rootHalf, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [singlet] using exclusion χ h 0
    · simp [singlet, rootHalf_ne_zero]
    · simp [singlet, rootHalf_ne_zero, h10]
    · simpa [singlet] using exclusion χ h 1
  · rintro ⟨c, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap, singlet]

section Places
variable {X : Type*}

/-- Two carriers with place amplitude `g` and spin amplitude `χ`. A slot is a place and a spin. -/
def pair (g : X → X → ℂ) (χ : State2) : X × Fin 2 → X × Fin 2 → ℂ :=
  fun a b => g a.1 b.1 * χ a.2 b.2

/-- **The exchange sign forces the entangled pair.** If swapping the places changes nothing, the
spins must carry the sign, and only the singlet does. -/
theorem exchange_forces_singlet (g : X → X → ℂ) (χ : State2) (hg : g ≠ 0) (hs : swap g = g)
    (h : swap (pair g χ) = (-1 : ℂ) • pair g χ) : ∃ c : ℂ, χ = c • singlet := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  refine (antisymmetric_iff χ).mp ?_
  ext i j
  have e := congrFun (congrFun h (x, i)) (y, j)
  have s : g y x = g x y := congrFun (congrFun hs x) y
  simp only [swap, pair, Pi.smul_apply, smul_eq_mul, s] at e ⊢
  exact mul_left_cancel₀ hy (by linear_combination e)

/-- **Two carriers sharing one mode are a singlet.** -/
theorem shared_mode (f : X → ℂ) (χ : State2) (hf : f ≠ 0)
    (h : swap (pair (fun x y => f x * f y) χ) = (-1 : ℂ) • pair (fun x y => f x * f y) χ) :
    ∃ c : ℂ, χ = c • singlet := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  refine exchange_forces_singlet _ χ ?_ ?_ h
  · intro h0
    exact mul_ne_zero hx hx (congrFun (congrFun h0 x) x)
  · ext a b
    exact mul_comm _ _

/-- Such a pair exists: the singlet has the exchange sign on any symmetric places. -/
theorem singlet_exchange (g : X → X → ℂ) (hs : swap g = g) :
    swap (pair g singlet) = (-1 : ℂ) • pair g singlet := by
  ext a b
  have s : g b.1 a.1 = g a.1 b.1 := congrFun (congrFun hs a.1) b.1
  have e := congrFun (congrFun ((antisymmetric_iff singlet).mpr ⟨1, by simp⟩) a.2) b.2
  simp only [swap, pair, Pi.smul_apply, smul_eq_mul, s] at e ⊢
  linear_combination g a.1 b.1 * e

/-- Move both carriers by `U`, leaving spin alone. -/
def move [Fintype X] (U : X → X → ℂ) (Ψ : X × Fin 2 → X × Fin 2 → ℂ) :
    X × Fin 2 → X × Fin 2 → ℂ :=
  fun a b => ∑ x, ∑ y, U a.1 x * U b.1 y * Ψ (x, a.2) (y, b.2)

/-- **The pair stays a singlet as it separates**, for motion that does not act on spin. -/
theorem move_pair [Fintype X] (U g : X → X → ℂ) (χ : State2) :
    move U (pair g χ) = pair (fun a b => ∑ x, ∑ y, U a x * U b y * g x y) χ := by
  ext a b
  simp only [move, pair, Finset.sum_mul, mul_assoc]

/-- Motion keeps the exchange sign, whatever the pair. -/
theorem move_exchange [Fintype X] (U : X → X → ℂ) (Ψ : X × Fin 2 → X × Fin 2 → ℂ)
    (h : swap Ψ = (-1 : ℂ) • Ψ) : swap (move U Ψ) = (-1 : ℂ) • move U Ψ := by
  ext a b
  simp only [swap, move, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e := congrFun (congrFun h (x, a.2)) (y, b.2)
  simp only [swap, Pi.smul_apply, smul_eq_mul] at e
  rw [e]; ring

end Places

/-- **The pair is entangled**: it is not a product of two one-carrier states. -/
theorem singlet_not_product :
    ¬ ∃ φ χ : Fin 2 → ℂ, ∀ i j, singlet i j = φ i * χ j := by
  rintro ⟨φ, χ, h⟩
  have h00 : 0 = φ 0 * χ 0 := by simpa [singlet] using h 0 0
  have h01 : rootHalf = φ 0 * χ 1 := by simpa [singlet] using h 0 1
  have h10 : -rootHalf = φ 1 * χ 0 := by simpa [singlet] using h 1 0
  have : rootHalf * rootHalf = 0 := by linear_combination φ 1 * χ 1 * h00 + rootHalf * h01 - φ 0 * χ 1 * h10
  exact rootHalf_ne_zero (mul_self_eq_zero.mp this)

/-! ## No signalling -/

/-- Local action `(A ⊗ B) ψ`: `A` on the first carrier, `B` on the second. -/
def apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State2) : State2 :=
  fun i j => ∑ a, ∑ b, A i a * B j b * ψ a b

private theorem complete_keeps {κ : Type*} [Fintype κ] (B : κ → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∑ k, (B k)ᴴ * B k = 1) (v : Fin 2 → ℂ) :
    ∑ k, ∑ j, Complex.normSq ((B k *ᵥ v) j) = ∑ j, Complex.normSq (v j) := by
  have key (w : Fin 2 → ℂ) : ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) = star w ⬝ᵥ w := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  have hs : ((∑ k, ∑ j, Complex.normSq ((B k *ᵥ v) j) : ℝ) : ℂ) =
      ∑ k, ((∑ j, Complex.normSq ((B k *ᵥ v) j) : ℝ) : ℂ) :=
    map_sum Complex.ofRealHom _ _
  rw [hs, key]
  simp_rw [key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← dotProduct_sum, ← sum_mulVec, hB, one_mulVec]

/-- **No signalling.** For any joint state, any reading `A` of the first carrier, and any complete
measurement `B` of the second, the first carrier's weights do not depend on `B`. -/
theorem no_signalling {κ : Type*} [Fintype κ] (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : κ → Matrix (Fin 2) (Fin 2) ℂ) (hB : ∑ k, (B k)ᴴ * B k = 1) (ψ : State2) :
    ∑ k, normSq2 (apply A (B k) ψ) = normSq2 (apply A 1 ψ) := by
  have e (C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
      apply A C ψ i j = (C *ᵥ fun b => ∑ a, A i a * ψ a b) j := by
    simp only [apply, mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [normSq2, e, one_mulVec]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => complete_keeps B hB _

/-! ## Bell -/

/-- The pair's correlation `⟨(M ⊗ N)⟩`. -/
def corr (M N : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (∑ i, ∑ j, star (singlet i j) * apply M N singlet i j).re

/-- **The pair is opposite along every axis**: the correlation is minus the cosine between them. -/
theorem corr_along (n m : Fin 3 → ℝ) : corr (along n) (along m) = -∑ k, n k * m k := by
  have hh : (starRingEnd ℂ) rootHalf = rootHalf := Complex.conj_ofReal _
  have e : ∑ i, ∑ j, star (singlet i j) * apply (along n) (along m) singlet i j =
      ((-∑ k, n k * m k : ℝ) : ℂ) := by
    rw [along_eq, along_eq]
    simp [apply, singlet, Fin.sum_univ_two, Fin.sum_univ_three, hh]
    linear_combination (-2 * (n 0 * m 0 + n 1 * m 1 + n 2 * m 2) : ℂ) * rootHalf_sq +
      (2 * rootHalf * rootHalf * (n 1 * m 1) : ℂ) * Complex.I_sq
  rw [corr, e, Complex.ofReal_re]

/-- The CHSH combination of four settings. -/
def chsh (a a' b b' : Fin 3 → ℝ) : ℝ :=
  corr (along a) (along b) + corr (along a) (along b') +
    corr (along a') (along b) - corr (along a') (along b')

/-- **The local bound.** If each side's answer is fixed by a shared record and its own setting,
the combination is at most two. -/
theorem local_bound {Λ : Type*} [Fintype Λ] (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1)
    (A A' B B' : Λ → ℝ) (hA : ∀ l, |A l| ≤ 1) (hA' : ∀ l, |A' l| ≤ 1) (hB : ∀ l, |B l| ≤ 1)
    (hB' : ∀ l, |B' l| ≤ 1) :
    |∑ l, p l * (A l * B l) + ∑ l, p l * (A l * B' l) + ∑ l, p l * (A' l * B l) -
      ∑ l, p l * (A' l * B' l)| ≤ 2 := by
  have e : ∑ l, p l * (A l * B l) + ∑ l, p l * (A l * B' l) + ∑ l, p l * (A' l * B l) -
      ∑ l, p l * (A' l * B' l) =
      ∑ l, p l * (A l * (B l + B' l) + A' l * (B l - B' l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (l : Λ) : |p l * (A l * (B l + B' l) + A' l * (B l - B' l))| ≤ p l * 2 := by
    rw [abs_mul, abs_of_nonneg (hp l)]
    refine mul_le_mul_of_nonneg_left ?_ (hp l)
    have h2 := abs_add_le (A l * (B l + B' l)) (A' l * (B l - B' l))
    rw [abs_mul, abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right (hA l) (abs_nonneg (B l + B' l))
    have h4 := mul_le_mul_of_nonneg_right (hA' l) (abs_nonneg (B l - B' l))
    have h5 : |B l + B' l| + |B l - B' l| ≤ 2 := by
      have b := abs_le.mp (hB l)
      have b' := abs_le.mp (hB' l)
      rcases abs_cases (B l + B' l) with x | x <;> rcases abs_cases (B l - B' l) with y | y <;>
        linarith [x.1, y.1, b.1, b.2, b'.1, b'.2]
    linarith
  calc _ ≤ ∑ l, p l * 2 := Finset.sum_le_sum fun l _ => hb l
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- The four settings: two perpendicular axes for one carrier, the two diagonals for the other. -/
def axisZ : Fin 3 → ℝ := ![0, 0, 1]
def axisX : Fin 3 → ℝ := ![1, 0, 0]
def diagonal : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]
def antidiagonal : Fin 3 → ℝ := ![-(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]

/-- **The pair reaches `2√2`.** -/
theorem chsh_eq : chsh axisZ axisX diagonal antidiagonal = -(2 * Real.sqrt 2) := by
  simp only [chsh, corr_along, Fin.sum_univ_three]
  simp [axisZ, axisX, diagonal, antidiagonal]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem chsh_violates : 2 < |chsh axisZ axisX diagonal antidiagonal| := by
  rw [chsh_eq, abs_neg, abs_of_pos (by positivity)]
  have : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **No shared record explains the pair.** No finite list of answers agreed in advance gives its
four correlations. -/
theorem no_local_record {Λ : Type*} [Fintype Λ] (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (A B : (Fin 3 → ℝ) → Λ → ℝ) (hA : ∀ n l, |A n l| ≤ 1)
    (hB : ∀ n l, |B n l| ≤ 1) :
    ¬ ∀ n m, corr (along n) (along m) = ∑ l, p l * (A n l * B m l) := by
  intro h
  have b := local_bound p hp h1 (A axisZ) (A axisX) (B diagonal) (B antidiagonal)
    (hA _) (hA _) (hB _) (hB _)
  have v := chsh_violates
  rw [chsh, h, h, h, h] at v
  linarith

end E8Action.Entanglement
