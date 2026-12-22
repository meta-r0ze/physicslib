import ParticleSubstrate.WilsonRoots
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Total inversion is a symmetry of the walk in every gauge field (CPT)

Reversing all four directions of a D4 sector is the product of four root reflections (`four_roots`).
It is therefore one of the sector's own moves, and it is a rotation, not a mirror. On spin it acts as
the chirality `γ`.

`total_inversion`: apply `γ`, invert the sites, and run the links backwards. The walk's Hamiltonian
changes sign. `reversed_evolution`: this is the same evolution with time reversed. The links may be any
matrices, and they may differ on the two walls (`wall_link_reverses`), because `γ` acts inside each wall.
So the symmetry survives a coupling that acts on one wall only.

This is what physics calls CPT, for one fermion line in a given gauge field. The gauge action is not
treated here. The serial tick applies its factors in a fixed order, so it has this symmetry up to that
order (`AutomatonRequirements.ordered_reverse_iff`).
-/
noncomputable section
namespace ParticleSubstrate.Inversion
open Matrix E8Action ConcreteFermion WilsonRoots
open scoped Kronecker

/-- Reflection in a vector of squared length two. -/
def reflect (r v : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => v i - (∑ j, v j * r j) * r i

/-- **Reversing all four directions is four root reflections.** -/
theorem four_roots (v : Fin 4 → ℤ) :
    reflect ![1,1,0,0] (reflect ![1,-1,0,0] (reflect ![0,0,1,1] (reflect ![0,0,1,-1] v))) = -v := by
  ext i
  fin_cases i <;> simp [reflect, Fin.sum_univ_four]

/-- Chirality on both walls. -/
def chirality : Matrix Sites Sites ℂ := fromBlocks gamma 0 0 gamma

theorem chirality_square : chirality * chirality = 1 := by
  simp [chirality, fromBlocks_multiply, gamma_square]

private theorem beta_reverses : gamma * beta * gamma = -beta := by
  rw [show gamma * beta = -(beta * gamma) by rw [beta_gamma, neg_neg], neg_mul, Matrix.mul_assoc,
    gamma_square, Matrix.mul_one]

private theorem spatial_kept (n : Fin 3 → ℝ) :
    gamma * PinAction.spatial n * gamma = PinAction.spatial n := by
  simp only [PinAction.spatial, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← alpha_gamma, Matrix.mul_assoc, gamma_square, Matrix.mul_one]

/-- Chirality turns a forward step into minus the backward step. -/
theorem along_reverses (n : Fin 3 → ℝ) : gamma * along n * gamma = -(along n)ᴴ := by
  have hadj : (along n)ᴴ = (1/2 : ℂ) • beta - (Complex.I/2) • PinAction.spatial n := by
    rw [along_formula]
    simp [conjTranspose_add, conjTranspose_smul, beta_hermitian.eq,
      (PinAction.spatial_hermitian n).eq, RCLike.star_def, neg_div, neg_smul, sub_eq_add_neg]
  rw [hadj, along_formula]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, beta_reverses,
    spatial_kept]
  module

/-- A root step on one wall only. -/
def wallLink (r : Root) : Bool → Matrix Sites Sites ℂ
  | false => fromBlocks (coefficient r) 0 0 0
  | true => fromBlocks 0 0 0 (coefficient r)

theorem wall_link_sum (r : Root) : wallLink r false + wallLink r true = link r := by
  simp [wallLink, link, fromBlocks_add]

theorem wall_link_reverses (r : Root) (w : Bool) :
    chirality * wallLink r w * chirality = -(wallLink r w)ᴴ := by
  cases w <;>
    simp [chirality, wallLink, fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_neg,
      coefficient, along_reverses]

/-- The coin and the wall hops change sign. -/
theorem onsite_reverses (m0 : ℝ) : chirality * onsite m0 * chirality = -onsite m0 := by
  have hh : gamma * DomainWallSpectrum.hop beta gamma * gamma =
      -DomainWallSpectrum.hop beta gamma := by
    simp only [DomainWallSpectrum.hop, DomainWallSpectrum.plus, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, beta_reverses]
    module
  have hb : gamma * DomainWallSpectrum.back beta gamma * gamma =
      -DomainWallSpectrum.back beta gamma := by
    simp only [DomainWallSpectrum.back, DomainWallSpectrum.minus, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, beta_reverses]
    module
  simp only [chirality, onsite, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, smul_zero, mul_smul_comm, smul_mul_assoc, beta_reverses, hh, hb, fromBlocks_neg, smul_neg]

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X]

/-- The walk in a gauge field: steps `L` carried by links `S`, on-site terms `O` carried by fields `F`. -/
def walk (rate : ι → ℝ) (L : ι → Matrix Sites Sites ℂ) (S : ι → Matrix X X ℂ)
    (O : κ → Matrix Sites Sites ℂ) (F : κ → Matrix X X ℂ) : Matrix (Sites × X) (Sites × X) ℂ :=
  ∑ i, (rate i : ℂ) • (L i ⊗ₖ S i + (L i)ᴴ ⊗ₖ (S i)ᴴ) + ∑ k, O k ⊗ₖ F k

/-- **Total inversion reverses the Hamiltonian.** `J` inverts the sites, and `S'`, `F'` are the inverted
links and fields. -/
theorem total_inversion (rate : ι → ℝ) (L : ι → Matrix Sites Sites ℂ) (S S' : ι → Matrix X X ℂ)
    (O : κ → Matrix Sites Sites ℂ) (F F' : κ → Matrix X X ℂ) (J : Matrix X X ℂ) (hJ : Jᴴ = J)
    (hL : ∀ i, chirality * L i * chirality = -(L i)ᴴ) (hO : ∀ k, chirality * O k * chirality = -O k)
    (hS : ∀ i, J * S i * J = (S' i)ᴴ) (hF : ∀ k, J * F k * J = F' k) :
    (chirality ⊗ₖ J) * walk rate L S O F * (chirality ⊗ₖ J) = -walk rate L S' O F' := by
  have hc : chiralityᴴ = chirality := by
    simp [chirality, fromBlocks_conjTranspose, gamma_hermitian.eq]
  have hL' (i) : chirality * (L i)ᴴ * chirality = -L i := by
    have h := congrArg conjTranspose (hL i)
    simpa [conjTranspose_mul, hc, Matrix.mul_assoc] using h
  have hS' (i) : J * (S i)ᴴ * J = S' i := by
    have h := congrArg conjTranspose (hS i)
    simpa [conjTranspose_mul, hJ, Matrix.mul_assoc] using h
  simp only [walk, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← mul_kronecker_mul, hL, hL', hO, hS, hS', hF, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    simp [kroneckerMap_apply]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    ext a b
    simp [kroneckerMap_apply]

/-- **The inverted walk is the walk run backwards.** -/
theorem reversed_evolution {n : Type*} [Fintype n] [DecidableEq n] (Q H H' : Matrix n n ℂ)
    (hQ : Q * Q = 1) (h : Q * H * Q = -H') (t : ℝ) :
    Q * NormedSpace.exp ((-Complex.I * t) • H) * Q = NormedSpace.exp ((Complex.I * t) • H') := by
  have hi : Q⁻¹ = Q := inv_eq_right_inv hQ
  have hu : IsUnit Q := IsUnit.of_mul_eq_one Q hQ
  have he := Matrix.exp_conj Q ((-Complex.I * t) • H) hu
  rw [hi, mul_smul_comm, smul_mul_assoc, h] at he
  rw [← he]
  congr 1
  module

/-! ## The inverted links on a lattice -/

section Lattice
variable {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]

/-- Inversion of the sites. The internal index is kept. -/
def invertSites : Matrix (G × C) (G × C) ℂ := fun x y => if (-x.1, x.2) = y then 1 else 0

/-- Step by `d`, carried by the link at the starting site. -/
def carry (d : G) (U : G → Matrix C C ℂ) : Matrix (G × C) (G × C) ℂ :=
  fun x y => if x.1 = y.1 + d then U y.1 x.2 y.2 else 0

/-- The link seen after inversion: the same bond, inverted and read from its other end. -/
def invertLink (d : G) (U : G → Matrix C C ℂ) : G → Matrix C C ℂ := fun z => (U (-z - d))ᴴ

omit [Fintype G] [Fintype C] in
theorem invert_hermitian : (invertSites : Matrix (G × C) (G × C) ℂ)ᴴ = invertSites := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [conjTranspose_apply, invertSites, Prod.mk.injEq]
  have h : (-y = x ∧ b = a) ↔ (-x = y ∧ a = b) := by
    rw [neg_eq_iff_eq_neg, eq_comm (a := y), eq_comm (a := b)]
  by_cases hh : -x = y ∧ a = b
  · rw [ite_eq_left (h.mpr hh), ite_eq_left hh, star_one]
  · rw [ite_eq_right (fun k => hh (h.mp k)), ite_eq_right hh, star_zero]

theorem invert_conj (A : Matrix (G × C) (G × C) ℂ) (x y : G × C) :
    (invertSites * A * invertSites : Matrix (G × C) (G × C) ℂ) x y = A (-x.1, x.2) (-y.1, y.2) := by
  have h1 : ∀ z, (invertSites * A : Matrix (G × C) (G × C) ℂ) x z = A (-x.1, x.2) z := by
    intro z; simp [mul_apply, invertSites]
  simp only [mul_apply (M := invertSites * A), h1]
  rw [Finset.sum_eq_single (-y.1, y.2)]
  · simp [invertSites]
  · intro z _ hz
    have : (-z.1, z.2) ≠ y := by
      rintro rfl; exact hz (by simp)
    simp [invertSites, this]
  · simp

/-- **Every gauge field has an inverted partner**, so `total_inversion` applies to all of them. -/
theorem carry_reverses (d : G) (U : G → Matrix C C ℂ) :
    invertSites * carry d U * invertSites = (carry d (invertLink d U))ᴴ := by
  ext x y
  rw [invert_conj, conjTranspose_apply]
  simp only [carry, invertLink]
  have h : (-x.1 = -y.1 + d) ↔ (y.1 = x.1 + d) := by
    constructor <;> intro h
    · rw [← neg_neg x.1, h]; abel
    · rw [h]; abel
  by_cases hh : y.1 = x.1 + d
  · rw [ite_eq_left (h.mpr hh), ite_eq_left hh, conjTranspose_apply, star_star,
      show -x.1 - d = -y.1 by rw [hh]; abel]
  · rw [ite_eq_right (fun k => hh (h.mp k)), ite_eq_right hh, star_zero]

end Lattice

end ParticleSubstrate.Inversion
