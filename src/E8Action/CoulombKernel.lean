import E8Action.ResponseLaw
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Neutral-source Coulomb kernel from the discrete Laplacian

The substrate Laplacian is source-neutral: `ResponseLaw.lap_sum_zero` gives
`Σₓ lap f x = 0`. On a nonempty finite substrate the old distributional kernel
`lap G(·,y) = δ_y` therefore cannot exist: summing over `x` gives `0 = 1`
(`not_delta_kernel`, `isEmpty_delta_kernel`). The canonical closed-substrate kernel is
instead the neutral-source Green function

`lap G(·,y) x = δ_xy − 1/|X|`,

normalized by `Σₓ G(x,y) = 0` to remove the additive constant kernel of the Laplacian.
The normalization is needed for uniqueness: adding a global constant to `G` leaves the
Laplacian equation and symmetry unchanged (`neutral_lap_add_const`). Existence on a
connected substrate is the standard finite-dimensional inversion of the Laplacian on its
zero-sum subspace; equivalently the only harmonic functions are the constants
(`harmonic_const_of_connected`). The module proves that characterization, uniqueness under
the normalization, and a nonempty singleton example; it does not construct the arbitrary
matrix inverse for a general permutation family.

The concrete `pathLap*` / `green2..4` functions below are Dirichlet Green functions (used by
`PMAtoms.LatticeGreen` and `PMAtoms.NuclearCharge`), not `Kernel` instances; they are
unaffected by the neutral-source replacement.

Paper 3 supplies the charge `Q`; the pair energy is `Σ_{i,j} Q i Q j G i j`.
-/

noncomputable section
namespace E8Action.CoulombKernel

open E8Action.ResponseLaw

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The old delta-source form is empty on a nonempty finite substrate -/

/-- **No delta-source kernel exists on a nonempty finite substrate:** summing
`lap G(·,y) = δ_y` over `x` contradicts `ResponseLaw.lap_sum_zero`. -/
theorem not_delta_kernel [Nonempty X] (e : Fin 3 → Equiv.Perm X) :
    ¬ ∃ G : X → X → ℝ,
      ∀ x y, lap e (fun z => G z y) x = if x = y then (1 : ℝ) else 0 := by
  rintro ⟨G, hG⟩
  let y : X := Classical.choice ‹Nonempty X›
  have hzero := lap_sum_zero e (fun z => G z y)
  have hsum : (∑ x : X, lap e (fun z => G z y) x) = 1 := by
    calc (∑ x : X, lap e (fun z => G z y) x)
        = ∑ x : X, (if x = y then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hG x y
      _ = 1 := by simp
  rw [hzero] at hsum
  norm_num at hsum

/-- The old kernel form as a subtype is empty on every nonempty finite substrate. -/
theorem isEmpty_delta_kernel [Nonempty X] (e : Fin 3 → Equiv.Perm X) :
    IsEmpty { G : X → X → ℝ //
      ∀ x y, lap e (fun z => G z y) x = if x = y then (1 : ℝ) else 0 } :=
  ⟨fun G => not_delta_kernel e ⟨G.1, G.2⟩⟩

/-! ## The canonical neutral-source kernel -/

/-- A canonical neutral-source Coulomb kernel: symmetric Green's function with
`lap G(·,y) x = δ_xy − 1/|X|`, normalized to zero column mean. The normalization removes the
Laplacian's additive constant kernel; without it, adding any global constant is another
symmetric solution (`neutral_lap_add_const`). -/
structure Kernel (e : Fin 3 → Equiv.Perm X) where
  green : X → X → ℝ
  lap_green : ∀ x y, lap e (fun z => green z y) x =
    (if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card X : ℝ)
  symm : ∀ x y, green x y = green y x
  mean_zero : ∀ y, ∑ x, green x y = 0

/-- The row means vanish too, by symmetry. -/
theorem Kernel.row_mean_zero {e : Fin 3 → Equiv.Perm X} (K : Kernel e) (y : X) :
    (∑ x, K.green y x) = 0 := by
  have h : (∑ x, K.green y x) = ∑ x, K.green x y := by
    apply Finset.sum_congr rfl
    intro x _
    exact K.symm y x
  rw [h, K.mean_zero y]

/-- The neutral source of each column sums to zero: `∑ₓ (δ_xy − 1/|X|) = 0`. -/
theorem neutral_source_sum_zero [Nonempty X] (y : X) :
    (∑ x : X,
      ((if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card X : ℝ))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x : X, (if x = y then (1 : ℝ) else 0)) = 1 := by simp
  have h2 : (∑ _x : X, (1 / (Fintype.card X : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
    field_simp
  rw [h1, h2, sub_self]

omit [DecidableEq X] in
/-- Adding a global constant to a column preserves the neutral-source Laplacian equation. -/
theorem neutral_lap_add_const (e : Fin 3 → Equiv.Perm X) (G : X → X → ℝ) (c : ℝ)
    (y : X) :
    lap e (fun z => G z y + c) = lap e (fun z => G z y) := by
  funext x
  unfold lap summand
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Static pair energy of a charge distribution. -/
def pairEnergy {e : Fin 3 → Equiv.Perm X} (K : Kernel e) (Q : X → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i * Q j * K.green i j

/-- Pair energy is symmetric under exchange of the kernel arguments. -/
theorem pairEnergy_symm {e : Fin 3 → Equiv.Perm X} (K : Kernel e) (Q : X → ℝ) :
    pairEnergy K Q = ∑ i, ∑ j, Q i * Q j * K.green j i := by
  unfold pairEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [K.symm j i]

/-- The substrate adjacency is connected when every site reaches every other by `Adj`. -/
def Connected (e : Fin 3 → Equiv.Perm X) : Prop :=
  ∀ x y : X, Relation.ReflTransGen (Adj e) x y

omit [DecidableEq X] in
/-- **On a connected substrate the Laplacian's kernel is the constants.** If `lap f = 0`,
every adjacent pair has equal values (maximum principle), and connectedness propagates the
value. -/
theorem harmonic_const_of_connected [Nonempty X] {e : Fin 3 → Equiv.Perm X}
    (hconn : Connected e) (f : X → ℝ) (h : ∀ x, lap e f x = 0) :
    ∃ c : ℝ, ∀ x, f x = c := by
  obtain ⟨x0, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset X) f Finset.univ_nonempty
  have hstep : ∀ x y : X, f x = f x0 → Adj e x y → f y = f x0 := by
    intro x y hx hxy
    have hterm : ∀ z : X, 0 ≤ w e x z * (f x - f z) := by
      intro z
      apply mul_nonneg
      · unfold w
        split_ifs <;> norm_num
      · exact sub_nonneg.mpr (by rw [hx]; exact hmax z (Finset.mem_univ z))
    have hsum : (∑ z : X, summand e f x z) = 0 := h x
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset X)) (fun z _ => hterm z)).mp
      (by simpa [lap, summand] using hsum) y (Finset.mem_univ y)
    have hw : w e x y = 1 := by simp [w, hxy]
    rw [hw, one_mul] at hall
    linarith
  have hreach : ∀ y : X, f y = f x0 := by
    intro y
    have hry := hconn x0 y
    induction hry with
    | refl => rfl
    | tail _ hbc ih => exact hstep _ _ ih hbc
  exact ⟨f x0, fun x => hreach x⟩

/-- The Laplacian's harmonic kernel is the constants: the stated existence condition for the
normalized neutral-source Green function on the closed substrate. On a nonempty connected
substrate this follows from `harmonic_const_of_connected`; the converse is the standard
finite-dimensional inversion of the Laplacian on its zero-sum subspace (not constructed for an
arbitrary permutation family here). -/
def HarmonicKernelConstants (e : Fin 3 → Equiv.Perm X) : Prop :=
  ∀ f : X → ℝ, (∀ x, lap e f x = 0) → ∃ c : ℝ, ∀ x, f x = c

omit [DecidableEq X] in
theorem harmonicKernelConstants_of_connected [Nonempty X] {e : Fin 3 → Equiv.Perm X}
    (hconn : Connected e) : HarmonicKernelConstants e :=
  fun f hf => harmonic_const_of_connected hconn f hf

/-- **Uniqueness under the zero-mean normalization.** On a connected substrate two
normalized symmetric neutral-source kernels with the same Laplacian are equal. -/
theorem Kernel.ext_green [Nonempty X] {e : Fin 3 → Equiv.Perm X} (hconn : Connected e)
    (K L : Kernel e) : K.green = L.green := by
  funext x y
  let d : X → ℝ := fun z => K.green z y - L.green z y
  have hd : ∀ z, lap e d z = 0 := by
    intro z
    have hsub : lap e d z =
        lap e (fun w => K.green w y) z - lap e (fun w => L.green w y) z := by
      simp only [d, lap, summand]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [hsub, K.lap_green z y, L.lap_green z y, sub_self]
  obtain ⟨c, hc⟩ := harmonic_const_of_connected hconn d hd
  have hsumd : (∑ z, d z) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, K.mean_zero y, L.mean_zero y, sub_self]
  have hsumc : (∑ z, d z) = (Fintype.card X : ℝ) * c := by
    simp [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  have hc0 : c = 0 := by
    have hzero : (Fintype.card X : ℝ) * c = 0 := by linarith [hsumd, hsumc]
    exact (mul_eq_zero.mp hzero).resolve_left hcard
  have hdx := hc x
  rw [hc0] at hdx
  exact sub_eq_zero.mp hdx

/-- Two normalized symmetric neutral-source kernels on a connected substrate are equal. -/
theorem Kernel.ext [Nonempty X] {e : Fin 3 → Equiv.Perm X} (hconn : Connected e)
    (K L : Kernel e) : K = L := by
  have h := Kernel.ext_green hconn K L
  cases K
  cases L
  simp_all

/-- **Nonempty existence example.** On the one-site connected substrate the neutral source is
zero and the zero Green function is the normalized symmetric kernel. -/
theorem singleton_kernel :
    Nonempty (Kernel (X := Fin 1) (fun _ : Fin 3 => Equiv.refl (Fin 1))) := by
  refine ⟨{
    green := fun _ _ => 0
    lap_green := ?_
    symm := by intro x y; rfl
    mean_zero := by intro y; simp
  }⟩
  intro x y
  fin_cases x
  fin_cases y
  simp [lap, summand]

/-- Two-site path Laplacian with Dirichlet ends. -/
def pathLap2 (f : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 2 * f 0 - f 1 else 2 * f 1 - f 0

/-- Two-site path Green's function `(1/3)[[2,1],[1,2]]`. -/
def green2 : Fin 2 → Fin 2 → ℝ :=
  !![(2/3 : ℝ), 1/3; 1/3, 2/3]

/-- **The two-site path kernel inverts the Laplacian.** -/
theorem pathLap2_green2 (i j : Fin 2) :
    pathLap2 (fun z => green2 z j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pathLap2, green2] <;> norm_num

/-- The concrete two-site kernel as a `Kernel`-shaped object (using a trivial
permutation family for the interface). -/
theorem green2_symm (i j : Fin 2) : green2 i j = green2 j i := by
  fin_cases i <;> fin_cases j <;> simp [green2]

/-- Three-site path Laplacian with Dirichlet ends. -/
def pathLap3 (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * f 0 - f 1, 2 * f 1 - f 0 - f 2, 2 * f 2 - f 1]

/-- Three-site path Green's function `(1/4)[[3,2,1],[2,4,2],[1,2,3]]`. -/
def green3 : Fin 3 → Fin 3 → ℝ :=
  !![(3/4 : ℝ), 2/4, 1/4; 2/4, 4/4, 2/4; 1/4, 2/4, 3/4]

theorem pathLap3_green3 (i j : Fin 3) :
    pathLap3 (fun z => green3 z j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pathLap3, green3] <;> norm_num

/-- Four-site path Laplacian with Dirichlet ends. -/
def pathLap4 (f : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * f 0 - f 1, 2 * f 1 - f 0 - f 2,
    2 * f 2 - f 1 - f 3, 2 * f 3 - f 2]

/-- Four-site path Green's function `(1/5)·min(i,j)(5−max(i,j))`. -/
def green4 : Fin 4 → Fin 4 → ℝ :=
  !![(4/5 : ℝ), 3/5, 2/5, 1/5;
     3/5, 6/5, 4/5, 2/5;
     2/5, 4/5, 6/5, 3/5;
     1/5, 2/5, 3/5, 4/5]

theorem pathLap4_green4 (i j : Fin 4) :
    pathLap4 (fun z => green4 z j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pathLap4, green4] <;> norm_num

end E8Action.CoulombKernel
