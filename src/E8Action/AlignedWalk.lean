import E8Action.ConfinedWalk
import E8Action.RotationAlgebra
import E8Action.RestPhaseBridge
import E8Action.SplitUpdate
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import E8Action.RectangularEvolution
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Normalized root hops, ordered walks and their rest-phase contract

This module assembles existing Hermitian cubic hops. A word and its reverse
with half angles give a symmetric split. Every factor is unitary. Reversing
the tick parameter gives the adjoint. This is inverse-time symmetry, not an
assertion of antiunitary physical time reversal or full root-group symmetry.
Covariance transforms the ordered word as well as its coefficients. A
palindrome alone does not make a noncommuting product permutation invariant.

The root alphabet and finite region are parameters. ParticleSubstrate supplies
the actual aligned roots. The normalized coefficient conditions are c*c=0
and c*c-adjoint+c-adjoint*c=1. With a partial-isometry shift these imply
N*N*N=N. A free rotation rate multiplies the angle, not the normalized hop.
No region, rate, physical carrier representation or factor order is selected.

A common rest involution collapses the rest word to one rotation. For the
existing eight-component beta and wall coin, a symmetric compensation makes
the rest tick exactly wallCoin(wallRate*t). Its certified zero modes stay fixed.
The identification of wallRate*t with a centred classical half-gap is a
parameter-matching condition. It is not a derived species law.
-/
noncomputable section
namespace E8Action.AlignedWalk
open Matrix
open scoped Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

structure Hop (n : Type*) [Fintype n] [DecidableEq n] where
  matrix : Matrix n n ℂ
  hermitian : matrix.IsHermitian
  cubic : matrix * matrix * matrix = matrix

/-- The existing confined-hop algebra, with all admission equations explicit. -/
def fromLink {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (S : Matrix X X ℂ) (c : Matrix I I ℂ) (hS : S*Sᴴ*S=S)
    (h0 : c*c=0) (h1 : c*cᴴ+cᴴ*c=1) : Hop (X × I) :=
  ⟨ConfinedWalk.truncHop S c, ConfinedWalk.truncHop_hermitian S c,
    ConfinedWalk.truncHop_cube S c hS h0 h1⟩

def rotate (N : Hop n) (t : ℝ) : Matrix n n ℂ :=
  ConfinedCarrier.axisStep N.matrix (Real.cos t) (Complex.I*Real.sin t)

theorem rotate_unitary (N : Hop n) (t : ℝ) : rotate N t ∈ unitary (Matrix n n ℂ) := by
  have h := ConfinedCarrier.axisStep_unitary' N.matrix N.hermitian N.cubic t
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem rotate_adjoint (N : Hop n) (t : ℝ) : (rotate N t)ᴴ = rotate N (-t) := by
  rw [rotate, ConfinedCarrier.axisStep_conjTranspose _ N.hermitian]
  simp only [rotate, Real.cos_neg, Real.sin_neg, RCLike.star_def, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

/-- On a periodic lattice the completed factor is the existing involution rotation. -/
theorem rotate_of_square (N : Hop n) (h : N.matrix*N.matrix=1) (t : ℝ) :
    rotate N t = LocalUnitary.rotation N.matrix t := by
  simp [rotate, ConfinedCarrier.axisStep, h, LocalUnitary.rotation]

variable {R : Type*}

def word (N : R → Hop n) (rate : R → ℝ) (rs : List R) (t : ℝ) : Matrix n n ℂ :=
  (rs.map fun r => rotate (N r) (rate r*t)).prod

theorem word_unitary (N : R → Hop n) (rate : R → ℝ) (rs : List R) (t : ℝ) :
    word N rate rs t ∈ unitary (Matrix n n ℂ) := by
  induction rs with
  | nil => exact (unitary _).one_mem
  | cons r rs ih => exact (unitary _).mul_mem (rotate_unitary _ _) ih

theorem word_adjoint (N : R → Hop n) (rate : R → ℝ) (rs : List R) (t : ℝ) :
    (word N rate rs t)ᴴ = word N rate rs.reverse (-t) := by
  induction rs with
  | nil => simp [word]
  | cons r rs ih =>
    change (rotate (N r) (rate r*t)*word N rate rs t)ᴴ = _
    rw [conjTranspose_mul, ih, rotate_adjoint]
    simp [word, List.reverse_cons, List.map_append, List.prod_append, mul_neg]

/-- Each root occurs twice at half angle; the on-site factor is central. -/
def tick (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (Q : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  word N rate rs (t/2) * Q t * word N rate rs.reverse (t/2)

theorem tick_unitary (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (Q : ℝ → Matrix n n ℂ) (hQ : ∀ t, Q t ∈ unitary (Matrix n n ℂ)) (t : ℝ) :
    tick N rate rs Q t ∈ unitary (Matrix n n ℂ) :=
  (unitary _).mul_mem ((unitary _).mul_mem (word_unitary _ _ _ _) (hQ t))
    (word_unitary _ _ _ _)

/-- Exact self-adjoint splitting. A physical time-reversal action needs its own intertwiner. -/
theorem tick_reverse (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (Q : ℝ → Matrix n n ℂ) (hQ : ∀ t, (Q t)ᴴ=Q (-t)) (t : ℝ) :
    (tick N rate rs Q t)ᴴ = tick N rate rs Q (-t) := by
  simp only [tick, conjTranspose_mul, word_adjoint, List.reverse_reverse, hQ]
  rw [show -(t/2)=(-t)/2 by ring]
  simp only [Matrix.mul_assoc]

/-- Commutation with every hop passes to its completed factor. -/
theorem rotate_commutes (N : Hop n) (C : Matrix n n ℂ)
    (h : C*N.matrix=N.matrix*C) (t : ℝ) : C*rotate N t=rotate N t*C := by
  have h2 : C*(N.matrix*N.matrix)=(N.matrix*N.matrix)*C := by
    calc _ = (C*N.matrix)*N.matrix := by rw [Matrix.mul_assoc]
         _ = _ := by rw [h, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  simp only [rotate, ConfinedCarrier.axisStep, mul_add, add_mul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h, h2]

theorem word_commutes (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (C : Matrix n n ℂ) (h : ∀ r ∈ rs, C*(N r).matrix=(N r).matrix*C) (t : ℝ) :
    C*word N rate rs t=word N rate rs t*C := by
  induction rs with
  | nil => simp [word]
  | cons r rs ih =>
    change C*(rotate (N r) _ * word N rate rs t) = _
    rw [← Matrix.mul_assoc, rotate_commutes _ _ (h r (by simp)), Matrix.mul_assoc,
      ih (fun s hs => h s (by simp [hs])), ← Matrix.mul_assoc]
    rfl

theorem tick_commutes (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (Q : ℝ → Matrix n n ℂ) (C : Matrix n n ℂ)
    (h : ∀ r ∈ rs, C*(N r).matrix=(N r).matrix*C) (hQ : ∀ t, C*Q t=Q t*C) (t : ℝ) :
    C*tick N rate rs Q t=tick N rate rs Q t*C := by
  have ha := word_commutes N rate rs C h (t/2)
  have hb := word_commutes N rate rs.reverse C (fun r hr => h r (List.mem_reverse.mp hr)) (t/2)
  unfold tick
  calc
    _ = (C*word N rate rs (t/2))*Q t*word N rate rs.reverse (t/2) := by noncomm_ring
    _ = (word N rate rs (t/2)*C)*Q t*word N rate rs.reverse (t/2) := by rw [ha]
    _ = word N rate rs (t/2)*(C*Q t)*word N rate rs.reverse (t/2) := by noncomm_ring
    _ = word N rate rs (t/2)*(Q t*C)*word N rate rs.reverse (t/2) := by rw [hQ]
    _ = word N rate rs (t/2)*Q t*(C*word N rate rs.reverse (t/2)) := by noncomm_ring
    _ = _ := by rw [hb]; noncomm_ring

/-- The cubic restriction agrees factor by factor with SplitUpdate. -/
def cubicHop {X : Type*} [Fintype X] [DecidableEq X] (e : Equiv.Perm X) (j : Fin 3) :
    Hop (X × ConcreteFermion.Sites) :=
  ⟨SplitUpdate.neighbor e j, SplitUpdate.neighbor_hermitian e j,
    by rw [SplitUpdate.neighbor_square, one_mul]⟩

theorem cubic_factor {X : Type*} [Fintype X] [DecidableEq X]
    (e : Equiv.Perm X) (j : Fin 3) (t : ℝ) :
    rotate (cubicHop e j) t = SplitUpdate.direction e j t :=
  rotate_of_square _ (SplitUpdate.neighbor_square e j) t

/-- The original nonsymmetric word is exactly the old split, not a new approximation. -/
theorem cubic_ordered {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 3 → Equiv.Perm X) (Q : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) (t : ℝ) :
    SplitUpdate.onsite Q * word (fun j => cubicHop (e j) j) (fun _ => 1) [0,1,2] t =
      SplitUpdate.update e Q t := by
  simp [word, cubic_factor, SplitUpdate.update, Matrix.mul_assoc]

/-- Covariance acts on the word. Full fixed-tick covariance additionally needs order invariance. -/
theorem word_covariant (N : R → Hop n) (rate : R → ℝ) (rs : List R)
    (a : R → R) (V : unitary (Matrix n n ℂ))
    (h : ∀ r, V.val*(N r).matrix=(N (a r)).matrix*V.val)
    (hr : ∀ r, rate (a r)=rate r) (t : ℝ) :
    V.val * word N rate rs t = word N rate (rs.map a) t * V.val := by
  have hf (r) : V.val*rotate (N r) (rate r*t)=rotate (N (a r)) (rate (a r)*t)*V.val := by
    have h2 : V.val*((N r).matrix*(N r).matrix)=
        ((N (a r)).matrix*(N (a r)).matrix)*V.val := by
      calc _ = (V.val*(N r).matrix)*(N r).matrix := by rw [Matrix.mul_assoc]
           _ = _ := by rw [h, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    simp only [rotate, ConfinedCarrier.axisStep, mul_add, add_mul, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h, h2, hr]
  induction rs with
  | nil => simp [word]
  | cons r rs ih =>
    change V.val*(rotate (N r) _ * word N rate rs t)=_
    rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    rfl

/-- A representation-equivalent block has the same complete characteristic polynomial. -/
theorem equivalent_blocks (A B : Matrix n n ℂ) (V : unitary (Matrix n n ℂ))
    (h : V.val*A=B*V.val) : A.charpoly=B.charpoly := by
  have he : B=V.val*A*V.valᴴ := by
    rw [h, Matrix.mul_assoc, show V.val*V.valᴴ=1 from V.property.2, mul_one]
  rw [he]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    show V.valᴴ*V.val=1 from V.property.1, one_mul]

/-- Complete hypotheses: identical domain and an actual unitary intertwiner, not scalar weights alone. -/
theorem generation_degeneracy (U : Fin 3 → Matrix n n ℂ)
    (V : Fin 3 → unitary (Matrix n n ℂ))
    (h : ∀ g, (V g).val*U 0=U g*(V g).val) :
    ∀ g h, (U g).charpoly=(U h).charpoly := by
  intro g h'
  exact (equivalent_blocks _ _ (V g) (h g)).symm.trans
    (equivalent_blocks _ _ (V h') (h h'))

/-- Exact equation for any supplied coefficient family on a group orbit. -/
theorem orbit_seed {G : Type*} [Group G] [MulAction G R]
    (rho : G →* unitary (Matrix n n ℂ)) (c : R → Matrix n n ℂ)
    (hc : ∀ g r, (rho g).val*c r=c (g • r)*(rho g).val)
    (r : R) (g : G) : c (g • r)=(rho g).val*c r*(rho g).valᴴ := by
  rw [hc, Matrix.mul_assoc, show (rho g).val*(rho g).valᴴ=1 from (rho g).property.2, mul_one]

/-- Stabilizer equations are necessary, including silent or internal actions. -/
theorem seed_stabilizer {G : Type*} [Group G] [MulAction G R]
    (rho : G →* unitary (Matrix n n ℂ)) (c : R → Matrix n n ℂ)
    (hc : ∀ g r, (rho g).val*c r=c (g • r)*(rho g).val)
    (r : R) (g : G) (hg : g • r=r) : (rho g).val*c r=c r*(rho g).val := by
  simpa [hg] using hc g r

/-- On a nonzero normalized mode, a scalar rescaling is discrete. -/
theorem normalized_scale (B : Matrix n n ℂ) (hB : B*B=1) (hne : B ≠ 0) (s : ℝ)
    (h : ((s : ℂ) • B)*((s : ℂ) • B)*((s : ℂ) • B)=(s : ℂ) • B) :
    s=0 ∨ s=1 ∨ s= -1 := by
  have he : ((s^3-s : ℝ) : ℂ) • B=0 := by
    have he := h
    simp only [smul_mul_smul_comm, hB, one_mul] at he
    rw [← sub_eq_zero, ← sub_smul] at he
    convert he using 1; push_cast; ring_nf
  have hz : s^3-s=0 := by
    rcases smul_eq_zero.mp he with hs | hb
    · exact_mod_cast hs
    · exact False.elim (hne hb)
  have hf : s*(s-1)*(s+1)=0 := by nlinarith [hz]
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- Palindromic order is not permutation invariance, even for the existing Clifford factors.
This counterexample is algebraic; no particular geometric symmetry is assigned to this swap. -/
theorem palindrome_not_permutation_invariant :
    let A := ConcreteFermion.beta
    let B := ConcreteFermion.alpha 0
    let R := LocalUnitary.rotation
    R A (Real.pi/4)*R B (Real.pi/4)*R B (Real.pi/4)*R A (Real.pi/4) ≠
      R B (Real.pi/4)*R A (Real.pi/4)*R A (Real.pi/4)*R B (Real.pi/4) := by
  dsimp only
  have sandwich (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A*A=1) (hAB : A*B= -(B*A)) (t : ℝ) :
      LocalUnitary.rotation A t*B*LocalUnitary.rotation A t=B := by
    have ht := RotationAlgebra.rotation_transport A B hAB (-t)
    rw [neg_neg] at ht
    rw [ht, Matrix.mul_assoc, RotationAlgebra.rotation_add A hA]
    simp [RotationAlgebra.rotation_zero]
  have hAB : ConcreteFermion.beta*ConcreteFermion.alpha 0 =
      -(ConcreteFermion.alpha 0*ConcreteFermion.beta) := by
    have h := ConcreteFermion.clifford.2.2.2 (0 : Fin 3)
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using h
  have collapse (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A*A=1) (hB : B*B=1)
      (hac : A*B= -(B*A)) :
      LocalUnitary.rotation A (Real.pi/4)*LocalUnitary.rotation B (Real.pi/4)*
        LocalUnitary.rotation B (Real.pi/4)*LocalUnitary.rotation A (Real.pi/4)=Complex.I • B := by
    rw [Matrix.mul_assoc (LocalUnitary.rotation A _) (LocalUnitary.rotation B _),
      RotationAlgebra.rotation_add B hB]
    rw [show Real.pi/4+Real.pi/4=Real.pi/2 by ring]
    simp only [LocalUnitary.rotation, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_add, mul_one]
    -- Restore the unexpanded outer rotations before the generic sandwich.
    change LocalUnitary.rotation A (Real.pi/4)*(Complex.I • B)*LocalUnitary.rotation A (Real.pi/4)=_
    rw [mul_smul_comm, smul_mul_assoc, sandwich A B hA hac]
  rw [collapse _ _ ConcreteFermion.beta_square (ConcreteFermion.clifford.1 0) hAB,
    collapse _ _ (ConcreteFermion.clifford.1 0) ConcreteFermion.beta_square
      (by rw [hAB, neg_neg])]
  intro h
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 2) h
  norm_num [ConcreteFermion.beta, ConcreteFermion.alpha] at he
  exact Complex.I_ne_zero he.symm

end E8Action.AlignedWalk
