import Mathlib.Tactic

/-!
# Linear lattice ripples

Relabelling invariance is an assumption in this module, not a consequence of the
capacity ledger. The plane-wave count uses the transverse-traceless gauge, also
an explicit gauge choice. All calculations are finite real algebra.
-/

noncomputable section
namespace E8Action.LinearGravity
open scoped BigOperators

/-- The four coordinate axes. -/
abbrev Axis := Fin 4

/-- A vector of difference symbols. -/
abbrev Vector := Axis → ℝ

/-- A ripple, with symmetric entries supplied separately. -/
abbrev Ripple := Axis → Axis → ℝ

/-- Symmetry of a ripple. -/
def Symmetric (h : Ripple) : Prop := ∀ i j, h i j = h j i

/-- The relabelling shift `p_i ξ_j + p_j ξ_i`. -/
def relabel (p ξ : Vector) (h : Ripple) : Ripple :=
  fun i j => h i j + p i * ξ j + p j * ξ i

/-- The squared Euclidean norm of `p`. -/
def pSq (p : Vector) : ℝ := ∑ i, p i ^ 2

/-- The squared Frobenius norm of a ripple. -/
def hSq (h : Ripple) : ℝ := ∑ i, ∑ j, h i j ^ 2

/-- The trace of a ripple. -/
def rippleTrace (h : Ripple) : ℝ := ∑ i, h i i

/-- Contract `p` with the first index of `h`. -/
def pMul (p : Vector) (h : Ripple) (i : Axis) : ℝ := ∑ j, p j * h j i

/-- The quadratic contraction `p^T h p`. -/
def pHp (p : Vector) (h : Ripple) : ℝ := ∑ i, ∑ j, p i * h i j * p j

/-- The four basic quadratic costs. -/
def costA (p : Vector) (h : Ripple) : ℝ := pSq p * hSq h
def costB (p : Vector) (h : Ripple) : ℝ := ∑ i, (pMul p h i) ^ 2
def costC (p : Vector) (h : Ripple) : ℝ := rippleTrace h * pHp p h
def costD (p : Vector) (h : Ripple) : ℝ := pSq p * (rippleTrace h) ^ 2

/-- The cost with coefficients `(a,b,c,d)`. -/
def cost (a b c d : ℝ) (p : Vector) (h : Ripple) : ℝ :=
  a * costA p h + b * costB p h + c * costC p h + d * costD p h

/-- Invariance under every relabelling of a symmetric ripple. -/
def RelabellingInvariant (a b c d : ℝ) : Prop :=
  ∀ h : Ripple, Symmetric h → ∀ p ξ : Vector,
    cost a b c d p (relabel p ξ h) = cost a b c d p h

private lemma symmetric_reversed (h : Ripple) (hh : Symmetric h) :
    h 1 0 = h 0 1 ∧ h 2 0 = h 0 2 ∧ h 3 0 = h 0 3 ∧
      h 2 1 = h 1 2 ∧ h 3 1 = h 1 3 ∧ h 3 2 = h 2 3 := by
  exact ⟨hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2⟩

/-- The canonical invariant cost is unchanged by relabelling. -/
theorem canonical_relabelling_invariant (a : ℝ) :
    RelabellingInvariant a (-2 * a) (2 * a) (-a) := by
  intro h hh p ξ
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  simp only [cost, costA, costB, costC, costD, pSq, hSq, rippleTrace, pMul, pHp,
    relabel, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]
  ring

/-- A coordinate vector. -/
def basis (i : Axis) : Vector := fun j => if j = i then 1 else 0

/-- The zero ripple. -/
def zeroRipple : Ripple := fun _ _ => 0

/-- A diagonal unit ripple. -/
def diagonalRipple (i : Axis) : Ripple := fun j k => if j = i ∧ k = i then 1 else 0

private lemma symmetric_zero : Symmetric zeroRipple := by
  intro i j
  rfl

private lemma symmetric_diagonal (i : Axis) : Symmetric (diagonalRipple i) := by
  intro j k
  by_cases hji : j = i <;> by_cases hki : k = i <;>
    simp [diagonalRipple, hji, hki]

private lemma fin4_01 : (0 : Axis) ≠ 1 := by decide
private lemma fin4_02 : (0 : Axis) ≠ 2 := by decide
private lemma fin4_03 : (0 : Axis) ≠ 3 := by decide
private lemma fin4_10 : (1 : Axis) ≠ 0 := by decide
private lemma fin4_12 : (1 : Axis) ≠ 2 := by decide
private lemma fin4_13 : (1 : Axis) ≠ 3 := by decide
private lemma fin4_20 : (2 : Axis) ≠ 0 := by decide
private lemma fin4_21 : (2 : Axis) ≠ 1 := by decide
private lemma fin4_23 : (2 : Axis) ≠ 3 := by decide
private lemma fin4_30 : (3 : Axis) ≠ 0 := by decide
private lemma fin4_31 : (3 : Axis) ≠ 1 := by decide
private lemma fin4_32 : (3 : Axis) ≠ 2 := by decide

/-- Relabelling invariance forces the canonical coefficient ratio. -/
theorem relabelling_invariant_ratio {a b c d : ℝ} (H : RelabellingInvariant a b c d) :
    b = -2 * a ∧ c = 2 * a ∧ d = -a := by
  have h₁ := H zeroRipple symmetric_zero (basis 0) (basis 1)
  have h₂ := H zeroRipple symmetric_zero (basis 0) (basis 0)
  have h₃ := H (diagonalRipple 1) (symmetric_diagonal 1) (basis 0) (basis 0)
  norm_num [cost, costA, costB, costC, costD, pSq, hSq, rippleTrace, pMul, pHp,
    relabel, basis, zeroRipple, Fin.sum_univ_four] at h₁ h₂
  simp only [cost, costA, costB, costC, costD, pSq, hSq, rippleTrace, pMul, pHp,
    relabel, basis, diagonalRipple, Fin.sum_univ_four] at h₃
  norm_num [fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
    fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] at h₃
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Relabelling invariance is equivalent to the canonical ratio. -/
theorem relabelling_invariant_iff (a b c d : ℝ) :
    RelabellingInvariant a b c d ↔ b = -2 * a ∧ c = 2 * a ∧ d = -a := by
  constructor
  · exact relabelling_invariant_ratio
  · rintro ⟨rfl, rfl, rfl⟩
    exact canonical_relabelling_invariant a

/-- The nine signed-permutation invariant quadratic costs. -/
def symCost0 (p : Vector) (h : Ripple) : ℝ := ∑ i, h i i ^ 2 * p i ^ 2
def symCost1 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i ^ 2 * p j ^ 2
def symCost2 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i * h i j * p i * p j
def symCost3 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i * h j j * p i ^ 2
def symCost4 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i i * h j j * p k ^ 2
def symCost5 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i i * h j k * p j * p k
def symCost6 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i j ^ 2 * p i ^ 2
def symCost7 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i j ^ 2 * p k ^ 2
def symCost8 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i j * h i k * p j * p k

/-- A general cost in the nine-dimensional signed-permutation invariant family. -/
def symmetricCost (k : Fin 9 → ℝ) (p : Vector) (h : Ripple) : ℝ :=
  k 0 * symCost0 p h + k 1 * symCost1 p h + k 2 * symCost2 p h +
    k 3 * symCost3 p h + k 4 * symCost4 p h + k 5 * symCost5 p h +
    k 6 * symCost6 p h + k 7 * symCost7 p h + k 8 * symCost8 p h

/-- Invariance of an arbitrary cost. -/
def InvariantCost (C : Vector → Ripple → ℝ) : Prop :=
  ∀ h : Ripple, Symmetric h → ∀ p ξ : Vector, C p (relabel p ξ h) = C p h

/-- A symmetric ripple with one off-diagonal pair equal to one. -/
def offDiagonalRipple (i j : Axis) : Ripple := fun r s =>
  basis i r * basis j s + basis j r * basis i s

private lemma symmetric_offDiagonal (i j : Axis) : Symmetric (offDiagonalRipple i j) := by
  intro r s
  simp only [offDiagonalRipple]
  ring

private lemma symmetric_relabel (p ξ : Vector) {h : Ripple} (hh : Symmetric h) :
    Symmetric (relabel p ξ h) := by
  intro i j
  simp only [relabel]
  rw [hh i j]
  ring

/-- Invariance of a cost in the nine-term family. -/
def SymmetricInvariant (k : Fin 9 → ℝ) : Prop := InvariantCost (symmetricCost k)

/-- The coefficient vector of the canonical invariant in the nine-term basis. -/
def einsteinCoefficients : Fin 9 → ℝ := ![0, 0, 0, 0, -1, 2, 0, 1, -2]

private lemma einsteinCoefficients_0 : einsteinCoefficients 0 = 0 := rfl
private lemma einsteinCoefficients_1 : einsteinCoefficients 1 = 0 := rfl
private lemma einsteinCoefficients_2 : einsteinCoefficients 2 = 0 := rfl
private lemma einsteinCoefficients_3 : einsteinCoefficients 3 = 0 := rfl
private lemma einsteinCoefficients_4 : einsteinCoefficients 4 = -1 := rfl
private lemma einsteinCoefficients_5 : einsteinCoefficients 5 = 2 := rfl
private lemma einsteinCoefficients_6 : einsteinCoefficients 6 = 0 := rfl
private lemma einsteinCoefficients_7 : einsteinCoefficients 7 = 1 := rfl
private lemma einsteinCoefficients_8 : einsteinCoefficients 8 = -2 := rfl

set_option maxRecDepth 10000 in
/-- The canonical cost in the nine-term basis. -/
theorem canonical_cost_eq_symmetric (a : ℝ) (h : Ripple) (hh : Symmetric h) (p : Vector) :
    cost a (-2 * a) (2 * a) (-a) p h = a * symmetricCost einsteinCoefficients p h := by
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  simp [cost, costA, costB, costC, costD, pSq, hSq, rippleTrace, pMul, pHp,
    symmetricCost, einsteinCoefficients_0, einsteinCoefficients_1, einsteinCoefficients_2,
    einsteinCoefficients_3, einsteinCoefficients_4, einsteinCoefficients_5,
    einsteinCoefficients_6, einsteinCoefficients_7, einsteinCoefficients_8,
    symCost0, symCost1, symCost2, symCost3,
    symCost4, symCost5, symCost6, symCost7, symCost8, Fin.sum_univ_four,
    fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
    fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32,
    h10, h20, h30, h21, h31, h32]
  ring

private lemma symmetricCost_smul (t : ℝ) (k : Fin 9 → ℝ) (p : Vector) (h : Ripple) :
    symmetricCost (fun i => t * k i) p h = t * symmetricCost k p h := by
  simp only [symmetricCost]
  ring

/-- The canonical coefficient vector is relabelling invariant. -/
theorem einsteinCoefficients_invariant : SymmetricInvariant einsteinCoefficients := by
  intro h hh p ξ
  have hc := canonical_relabelling_invariant 1 h hh p ξ
  rw [canonical_cost_eq_symmetric 1 h hh p,
    canonical_cost_eq_symmetric 1 (relabel p ξ h) (symmetric_relabel p ξ hh) p] at hc
  simpa using hc

/-- Among the nine symmetric costs, relabelling invariance selects exactly the
canonical ray. -/
theorem symmetric_relabelling_invariant_ratio {k : Fin 9 → ℝ}
    (H : SymmetricInvariant k) :
    k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 ∧
      k 5 = -2 * k 4 ∧ k 6 = 0 ∧ k 7 = -k 4 ∧ k 8 = 2 * k 4 := by
  have w1 := H zeroRipple symmetric_zero (basis 3) (basis 2)
  have w2 := H (diagonalRipple 0) (symmetric_diagonal 0)
    (basis 0 + basis 3) (-basis 0)
  have w3 := H zeroRipple symmetric_zero (basis 3) (basis 3)
  have w4 := H (diagonalRipple 0) (symmetric_diagonal 0) (basis 3) (-basis 3)
  have w5 := H (offDiagonalRipple 0 1) (symmetric_offDiagonal 0 1)
    (basis 1 + basis 2 + basis 3) (-basis 0)
  have w6 := H (offDiagonalRipple 0 1) (symmetric_offDiagonal 0 1)
    (basis 0 + basis 1) (-basis 0)
  have w7 := H (diagonalRipple 0) (symmetric_diagonal 0)
    (basis 2 + basis 3) (-basis 2)
  have w8 := H (offDiagonalRipple 0 1) (symmetric_offDiagonal 0 1)
    (basis 0 + basis 1 + basis 3) (-basis 3)
  simp [SymmetricInvariant, InvariantCost, symmetricCost, symCost0, symCost1, symCost2,
    symCost3, symCost4, symCost5, symCost6, symCost7, symCost8, relabel, basis,
    zeroRipple, diagonalRipple, offDiagonalRipple, Fin.sum_univ_four, Pi.add_apply, Pi.neg_apply,
    fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
    fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] at w1 w2 w3 w4 w5 w6 w7 w8
  ring_nf at w1 w2 w3 w4 w5 w6 w7 w8
  repeat' constructor
  all_goals linarith

/-- Relabelling invariance in the nine-term family is equivalent to the
canonical coefficient relations. -/
theorem symmetric_relabelling_invariant_iff (k : Fin 9 → ℝ) :
    SymmetricInvariant k ↔
      k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 ∧
        k 5 = -2 * k 4 ∧ k 6 = 0 ∧ k 7 = -k 4 ∧ k 8 = 2 * k 4 := by
  constructor
  · exact symmetric_relabelling_invariant_ratio
  · rintro ⟨h0, h1, h2, h3, h5, h6, h7, h8⟩
    have hkvec : k = fun i => (-k 4) * einsteinCoefficients i := by
      funext i
      fin_cases i <;>
        simp [einsteinCoefficients_0, einsteinCoefficients_1, einsteinCoefficients_2,
          einsteinCoefficients_3, einsteinCoefficients_4, einsteinCoefficients_5,
          einsteinCoefficients_6, einsteinCoefficients_7, einsteinCoefficients_8,
          h0, h1, h2, h3, h5, h6, h7, h8] <;> ring
    have hEq : symmetricCost k = fun p h => (-k 4) * symmetricCost einsteinCoefficients p h := by
      funext p h
      conv_lhs => rw [hkvec]
      rw [symmetricCost_smul]
    change InvariantCost (symmetricCost k)
    rw [hEq]
    intro h hh p ξ
    have hc := einsteinCoefficients_invariant h hh p ξ
    dsimp only
    rw [hc]

/-! ## Linearized curvature in a diagonal metric -/

/-- The metric contraction `p²`. -/
def metricPSq (s p : Vector) : ℝ := ∑ i, s i * p i ^ 2

/-- The metric Frobenius contraction of `h` with itself. -/
def metricHSq (s : Vector) (h : Ripple) : ℝ := ∑ i, ∑ j, s i * s j * h i j ^ 2

/-- The metric trace of `h`. -/
def metricTrace (s : Vector) (h : Ripple) : ℝ := ∑ i, s i * h i i

/-- Contract `p` with the first index, raising that index with `s`. -/
def metricMul (s p : Vector) (h : Ripple) (i : Axis) : ℝ := ∑ j, s j * p j * h j i

/-- The fully contracted `p h p`. -/
def metricHp (s p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, s i * s j * p i * h i j * p j

/-- The four metric quadratic costs. -/
def metricCostA (s p : Vector) (h : Ripple) : ℝ := metricPSq s p * metricHSq s h
def metricCostB (s p : Vector) (h : Ripple) : ℝ := ∑ i, s i * (metricMul s p h i) ^ 2
def metricCostC (s p : Vector) (h : Ripple) : ℝ := metricTrace s h * metricHp s p h
def metricCostD (s p : Vector) (h : Ripple) : ℝ := metricPSq s p * (metricTrace s h) ^ 2

/-- The canonical metric cost with arbitrary coefficients. -/
def metricCost (a b c d : ℝ) (s p : Vector) (h : Ripple) : ℝ :=
  a * metricCostA s p h + b * metricCostB s p h + c * metricCostC s p h +
    d * metricCostD s p h

/-- The linearized Ricci tensor, with both indices lowered. -/
def linearizedRicci (s p : Vector) (h : Ripple) (i j : Axis) : ℝ :=
  (p i * metricMul s p h j + p j * metricMul s p h i -
    p i * p j * metricTrace s h - metricPSq s p * h i j) / 2

/-- The scalar curvature of the linearized Ricci tensor. -/
def linearizedRicciScalar (s p : Vector) (h : Ripple) : ℝ :=
  ∑ i, s i * linearizedRicci s p h i i

/-- The linearized Einstein tensor, defined from the linearized Ricci tensor. -/
def linearizedEinstein (s p : Vector) (h : Ripple) (i j : Axis) : ℝ :=
  linearizedRicci s p h i j - if i = j then s i * linearizedRicciScalar s p h / 2 else 0

/-- Pair a ripple with a symmetric tensor using the metric. -/
def metricPair (s : Vector) (h g : Ripple) : ℝ := ∑ i, ∑ j, s i * s j * h i j * g i j

/-- Euclidean diagonal signs. -/
def euclideanSigns : Vector := fun _ => 1

/-- One time direction and three spatial directions. -/
def lorentzSigns : Vector := ![ -1, 1, 1, 1]

private lemma lorentzSigns_0 : lorentzSigns 0 = -1 := rfl
private lemma lorentzSigns_1 : lorentzSigns 1 = 1 := rfl
private lemma lorentzSigns_2 : lorentzSigns 2 = 1 := rfl
private lemma lorentzSigns_3 : lorentzSigns 3 = 1 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000 in
/-- In Euclidean signs, the canonical cost is `-2` times the Einstein pairing. -/
theorem metric_canonical_cost_eq_pair_euclidean (p : Vector) (h : Ripple) (hh : Symmetric h) :
    metricCost 1 (-2) 2 (-1) euclideanSigns p h =
      -2 * metricPair euclideanSigns h (linearizedEinstein euclideanSigns p h) := by
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  simp [euclideanSigns, metricCost, metricCostA, metricCostB, metricCostC, metricCostD,
    metricPSq, metricHSq, metricTrace, metricMul, metricHp, linearizedEinstein,
    linearizedRicci, linearizedRicciScalar, metricPair, Fin.sum_univ_four,
    h10, h20, h30, h21, h31, h32]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000 in
/-- In one-time-direction signs, the same identity holds for the Lorentzian tensor. -/
theorem metric_canonical_cost_eq_pair_lorentz (p : Vector) (h : Ripple) (hh : Symmetric h) :
    metricCost 1 (-2) 2 (-1) lorentzSigns p h =
      -2 * metricPair lorentzSigns h (linearizedEinstein lorentzSigns p h) := by
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  simp [lorentzSigns, lorentzSigns_0, lorentzSigns_1, lorentzSigns_2, lorentzSigns_3,
    Matrix.cons_val, metricCost, metricCostA, metricCostB, metricCostC, metricCostD, metricPSq,
    metricHSq, metricTrace, metricMul, metricHp, linearizedEinstein, linearizedRicci,
    linearizedRicciScalar, metricPair, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]
  ring

/-- Pointwise addition of two ripples. -/
def addRipple (h η : Ripple) : Ripple := fun i j => h i j + η i j

private lemma symmetric_addRipple {h η : Ripple} (hh : Symmetric h) (hη : Symmetric η) :
    Symmetric (addRipple h η) := by
  intro i j
  simp only [addRipple]
  rw [hh i j, hη i j]

/-- The quadratic first variation, with ripple addition made explicit. -/
def quadraticVariation (C : Vector → Ripple → ℝ) (p : Vector) (h η : Ripple) : ℝ :=
  C p (addRipple h η) - C p h - C p η

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Varying the Euclidean canonical cost gives `-4` times the Einstein pairing. -/
theorem quadraticVariation_euclidean (p : Vector) (h η : Ripple)
    (hh : Symmetric h) (hη : Symmetric η) :
    quadraticVariation (metricCost 1 (-2) 2 (-1) euclideanSigns) p h η =
      -4 * metricPair euclideanSigns η (linearizedEinstein euclideanSigns p h) := by
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  rcases symmetric_reversed η hη with ⟨e10, e20, e30, e21, e31, e32⟩
  simp [quadraticVariation, addRipple, metricCost, metricCostA, metricCostB, metricCostC,
    metricCostD, metricPSq, metricHSq, metricTrace, metricMul, metricHp, euclideanSigns,
    linearizedEinstein, linearizedRicci, linearizedRicciScalar, metricPair, Fin.sum_univ_four,
    h10, h20, h30, h21, h31, h32, e10, e20, e30, e21, e31, e32]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The same first-variation formula in one-time-direction signs. -/
theorem quadraticVariation_lorentz (p : Vector) (h η : Ripple)
    (hh : Symmetric h) (hη : Symmetric η) :
    quadraticVariation (metricCost 1 (-2) 2 (-1) lorentzSigns) p h η =
      -4 * metricPair lorentzSigns η (linearizedEinstein lorentzSigns p h) := by
  rcases symmetric_reversed h hh with ⟨h10, h20, h30, h21, h31, h32⟩
  rcases symmetric_reversed η hη with ⟨e10, e20, e30, e21, e31, e32⟩
  simp [quadraticVariation, addRipple, metricCost, metricCostA, metricCostB, metricCostC,
    metricCostD, metricPSq, metricHSq, metricTrace, metricMul, metricHp, lorentzSigns,
    lorentzSigns_0, lorentzSigns_1, lorentzSigns_2, lorentzSigns_3, Matrix.cons_val,
    linearizedEinstein, linearizedRicci, linearizedRicciScalar, metricPair, Fin.sum_univ_four,
    h10, h20, h30, h21, h31, h32, e10, e20, e30, e21, e31, e32]
  ring

/-! ## Plane waves in one-time-direction signature -/

/-- A plane-wave difference vector `(ω,0,0,k)`. -/
def waveVector (ω k : ℝ) : Vector := ![ω, 0, 0, k]

/-- The transverse-traceless family with components `h₁₁=a`, `h₁₂=b`, `h₂₂=c`. -/
def transverseRipple (a b c : ℝ) : Ripple := fun i j =>
  if i = 1 ∧ j = 1 then a else
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b else
      if i = 2 ∧ j = 2 then c else 0

/-- The transverse family is symmetric. -/
theorem symmetric_transverseRipple (a b c : ℝ) : Symmetric (transverseRipple a b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [transverseRipple, fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
      fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32]

/-- The time row of a transverse ripple vanishes. -/
theorem transverseRipple_time (a b c : ℝ) (j : Axis) : transverseRipple a b c 0 j = 0 := by
  fin_cases j <;>
    simp [transverseRipple, fin4_01, fin4_02, fin4_03]

/-- The longitudinal row of a transverse ripple vanishes. -/
theorem transverseRipple_longitudinal (a b c : ℝ) (j : Axis) : transverseRipple a b c 3 j = 0 := by
  fin_cases j <;>
    simp [transverseRipple, fin4_30, fin4_31, fin4_32]

/-- The expected Einstein components in the transverse family. -/
def expectedTransverseEinstein (ω k a b c : ℝ) : Ripple :=
  ![ ![-k ^ 2 * (a + c) / 2, 0, 0, -k * ω * (a + c) / 2],
     ![0, c * (k ^ 2 - ω ^ 2) / 2, b * (ω ^ 2 - k ^ 2) / 2, 0],
     ![0, b * (ω ^ 2 - k ^ 2) / 2, a * (k ^ 2 - ω ^ 2) / 2, 0],
     ![ -k * ω * (a + c) / 2, 0, 0, -ω ^ 2 * (a + c) / 2] ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The linearized Einstein tensor of a transverse plane wave. -/
theorem transverseEinstein_eq (ω k a b c : ℝ) (i j : Axis) :
    linearizedEinstein lorentzSigns (waveVector ω k) (transverseRipple a b c) i j =
      expectedTransverseEinstein ω k a b c i j := by
  fin_cases i <;> fin_cases j <;>
    simp [linearizedEinstein, linearizedRicci, linearizedRicciScalar, metricPSq, metricHSq,
      metricTrace, metricMul, metricHp, lorentzSigns, lorentzSigns_0, lorentzSigns_1,
      lorentzSigns_2, lorentzSigns_3, Matrix.cons_val, waveVector, transverseRipple,
      expectedTransverseEinstein, Fin.sum_univ_four,
      fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
      fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] <;>
    (try ring) <;> simp

/-- The source-free equation in the transverse family. -/
def TransverseSourceFree (ω k a b c : ℝ) : Prop :=
  ∀ i j, linearizedEinstein lorentzSigns (waveVector ω k) (transverseRipple a b c) i j = 0

/-- The source-free equation forces the trace and dispersion constraints. -/
theorem transverse_source_free_constraints (ω k a b c : ℝ) (hk : k ≠ 0)
    (H : TransverseSourceFree ω k a b c) :
    a + c = 0 ∧ (ω ^ 2 - k ^ 2) * a = 0 ∧ (ω ^ 2 - k ^ 2) * b = 0 := by
  have h00 := H 0 0
  have h22 := H 2 2
  have h12 := H 1 2
  rw [transverseEinstein_eq] at h00 h22 h12
  have h00' : -k ^ 2 * (a + c) / 2 = 0 := by
    simpa [expectedTransverseEinstein] using h00
  have h22' : a * (k ^ 2 - ω ^ 2) / 2 = 0 := by
    simpa [expectedTransverseEinstein] using h22
  have h12' : b * (ω ^ 2 - k ^ 2) / 2 = 0 := by
    simpa [expectedTransverseEinstein] using h12
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hacprod : k ^ 2 * (a + c) = 0 := by
    calc
      k ^ 2 * (a + c) = -2 * (-k ^ 2 * (a + c) / 2) := by ring
      _ = 0 := by rw [h00']; ring
  have hac : a + c = 0 := by
    rcases mul_eq_zero.mp hacprod with h | h
    · exact (hk2 h).elim
    · exact h
  have haprod : (ω ^ 2 - k ^ 2) * a = 0 := by
    calc
      (ω ^ 2 - k ^ 2) * a = -2 * (a * (k ^ 2 - ω ^ 2) / 2) := by ring
      _ = 0 := by rw [h22']; ring
  have hbprod : (ω ^ 2 - k ^ 2) * b = 0 := by
    calc
      (ω ^ 2 - k ^ 2) * b = 2 * (b * (ω ^ 2 - k ^ 2) / 2) := by ring
      _ = 0 := by rw [h12']; ring
  exact ⟨hac, haprod, hbprod⟩

/-- The trace and dispersion constraints imply the source-free equation. -/
theorem transverse_source_free_of_constraints (ω k a b c : ℝ)
    (H : a + c = 0 ∧ (ω ^ 2 - k ^ 2) * a = 0 ∧ (ω ^ 2 - k ^ 2) * b = 0) :
    TransverseSourceFree ω k a b c := by
  intro i j
  rw [transverseEinstein_eq]
  have ha' : a * (k ^ 2 - ω ^ 2) = 0 := by
    calc
      a * (k ^ 2 - ω ^ 2) = -((ω ^ 2 - k ^ 2) * a) := by ring
      _ = 0 := by rw [H.2.1]; ring
  have hb' : b * (ω ^ 2 - k ^ 2) = 0 := by
    calc
      b * (ω ^ 2 - k ^ 2) = (ω ^ 2 - k ^ 2) * b := by ring
      _ = 0 := by rw [H.2.2]
  have hc : c = -a := by linarith [H.1]
  fin_cases i <;> fin_cases j <;>
    simp [expectedTransverseEinstein, hc, ha', hb'] <;> ring

/-- Source-free transverse waves satisfy exactly the trace and dispersion constraints. -/
theorem transverse_source_free_iff (ω k a b c : ℝ) (hk : k ≠ 0) :
    TransverseSourceFree ω k a b c ↔
      a + c = 0 ∧ (ω ^ 2 - k ^ 2) * a = 0 ∧ (ω ^ 2 - k ^ 2) * b = 0 := by
  exact ⟨transverse_source_free_constraints ω k a b c hk,
    transverse_source_free_of_constraints ω k a b c⟩

/-- At light speed the source-free transverse solutions are precisely `c = -a`. -/
theorem transverse_null_source_free_iff (ω k a b c : ℝ) (hk : k ≠ 0)
    (hnull : ω ^ 2 = k ^ 2) : TransverseSourceFree ω k a b c ↔ c = -a := by
  rw [transverse_source_free_iff ω k a b c hk]
  constructor
  · intro H
    linarith [H.1]
  · intro hc
    have hD : ω ^ 2 - k ^ 2 = 0 := sub_eq_zero.mpr hnull
    exact ⟨by linarith, by rw [hD]; ring, by rw [hD]; ring⟩

/-- Away from light speed the only transverse source-free ripple is zero. -/
theorem transverse_off_null_eq_zero (ω k a b c : ℝ) (hk : k ≠ 0)
    (hn : ω ^ 2 ≠ k ^ 2) (H : TransverseSourceFree ω k a b c) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc := transverse_source_free_constraints ω k a b c hk H
  have hD : ω ^ 2 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hn
  have ha : a = 0 := by
    rcases mul_eq_zero.mp hc.2.1 with h | h
    · exact (hD h).elim
    · exact h
  have hb : b = 0 := by
    rcases mul_eq_zero.mp hc.2.2 with h | h
    · exact (hD h).elim
    · exact h
  exact ⟨ha, hb, by linarith [hc.1]⟩

/-- Scalar multiplication of a ripple. -/
def scaleRipple (t : ℝ) (h : Ripple) : Ripple := fun i j => t * h i j

/-- The plus polarization. -/
def plusPolarization : Ripple := transverseRipple 1 0 (-1)

/-- The cross polarization. -/
def crossPolarization : Ripple := transverseRipple 0 1 0

/-- Every null transverse solution is a combination of plus and cross. -/
theorem transverseRipple_decompose (a b : ℝ) :
    transverseRipple a b (-a) =
      addRipple (scaleRipple a plusPolarization) (scaleRipple b crossPolarization) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [transverseRipple, plusPolarization, crossPolarization, scaleRipple, addRipple,
      fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
      fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] <;> ring

/-- Plus and cross are linearly independent. -/
theorem polarizations_independent {u v : ℝ}
    (H : addRipple (scaleRipple u plusPolarization) (scaleRipple v crossPolarization) = zeroRipple) :
    u = 0 ∧ v = 0 := by
  have h11 := congrFun (congrFun H 1) 1
  have h12 := congrFun (congrFun H 1) 2
  simp [addRipple, scaleRipple, plusPolarization, crossPolarization, transverseRipple,
    zeroRipple, fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
    fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] at h11 h12
  constructor <;> linarith

/-- The metric norm of a plane-wave vector. -/
theorem metricPSq_waveVector (ω k : ℝ) :
    metricPSq lorentzSigns (waveVector ω k) = k ^ 2 - ω ^ 2 := by
  simp [metricPSq, waveVector, lorentzSigns, lorentzSigns_0, lorentzSigns_1,
    lorentzSigns_2, lorentzSigns_3, Matrix.cons_val, Fin.sum_univ_four]
  ring

/-- The source-free transverse waves travel at light speed exactly on the null cone. -/
theorem wave_null_iff (ω k : ℝ) :
    metricPSq lorentzSigns (waveVector ω k) = 0 ↔ ω ^ 2 = k ^ 2 := by
  rw [metricPSq_waveVector]
  constructor <;> intro h <;> linarith

/-- The nine symmetric basis costs are linearly independent. -/
theorem symmetricCost_independent (k : Fin 9 → ℝ)
    (H : ∀ p h, Symmetric h → symmetricCost k p h = 0) : k = 0 := by
  have e1 := H (basis 3) (diagonalRipple 0) (symmetric_diagonal 0)
  have e2 := H (basis 3) (offDiagonalRipple 0 1) (symmetric_offDiagonal 0 1)
  have e3 := H (basis 1) (offDiagonalRipple 0 1) (symmetric_offDiagonal 0 1)
  have e4 := H (basis 0) (diagonalRipple 0) (symmetric_diagonal 0)
  have e5 := H (basis 3) (addRipple (diagonalRipple 0) (diagonalRipple 1))
    (symmetric_addRipple (symmetric_diagonal 0) (symmetric_diagonal 1))
  have e6 := H (basis 1) (addRipple (diagonalRipple 0) (diagonalRipple 1))
    (symmetric_addRipple (symmetric_diagonal 0) (symmetric_diagonal 1))
  have e7 := H (basis 1 + basis 2)
    (addRipple (diagonalRipple 0) (offDiagonalRipple 1 2))
    (symmetric_addRipple (symmetric_diagonal 0) (symmetric_offDiagonal 1 2))
  have e8 := H (basis 1 + basis 2)
    (addRipple (offDiagonalRipple 0 1) (offDiagonalRipple 0 2))
    (symmetric_addRipple (symmetric_offDiagonal 0 1) (symmetric_offDiagonal 0 2))
  have e9 := H (basis 0 + basis 1)
    (addRipple (diagonalRipple 0) (offDiagonalRipple 0 1))
    (symmetric_addRipple (symmetric_diagonal 0) (symmetric_offDiagonal 0 1))
  simp [symmetricCost, symCost0, symCost1, symCost2, symCost3, symCost4, symCost5,
    symCost6, symCost7, symCost8, basis, diagonalRipple, offDiagonalRipple, addRipple,
    Fin.sum_univ_four, Pi.add_apply,
    fin4_01, fin4_02, fin4_03, fin4_10, fin4_12, fin4_13,
    fin4_20, fin4_21, fin4_23, fin4_30, fin4_31, fin4_32] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  ring_nf at e1 e2 e3 e4 e5 e6 e7 e8 e9
  funext i
  fin_cases i <;> simp <;> linarith

end E8Action.LinearGravity
