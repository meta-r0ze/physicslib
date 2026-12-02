import PMAction.AlignedRestPhase

/-!
# Partial-isometry root-link Fourier symbols

For a nilpotent directed link c, support c = c*c-adjoint+c-adjoint*c.
A unit-modulus character gives a Hermitian symbol whose square is that
support. Admission requires the support to be a projector, not identity.
The existing cubic-hop completion rotates its support and fixes the
complement. It is unitary. Full normalization is a corollary.

The rest symbol is an ordered product around a supplied on-site coin.
These equations select no seeds, rates, physical vacuum or occupied mode.
-/
noncomputable section
namespace PMAction.RootLinkSymbol
open Matrix AlignedWalk
open scoped Kronecker ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector onto the modes covered by an admitted directed link. -/
def support (c : Matrix n n ℂ) := c*cᴴ+cᴴ*c

def matrix (c : Matrix n n ℂ) (z : ℂ) := z • c+star z • cᴴ

omit [Fintype n] [DecidableEq n] in
theorem hermitian (c : Matrix n n ℂ) (z : ℂ) : (matrix c z).IsHermitian := by
  change (matrix c z)ᴴ=matrix c z
  simp [matrix,conjTranspose_smul,RCLike.star_def,add_comm]

theorem square (c : Matrix n n ℂ) (h0 : c*c=0)
    (z : ℂ) (hz : z*star z=1) : matrix c z*matrix c z=support c := by
  have hh : cᴴ*cᴴ=0 := by rw [← conjTranspose_mul,h0,conjTranspose_zero]
  have hz' : star z*z=1 := by simpa only [mul_comm] using hz
  simp only [matrix,add_mul,mul_add,smul_mul_smul_comm,h0,hh,smul_zero,
    zero_add,add_zero,hz,hz',one_smul]
  simpa only [support] using add_comm (cᴴ*c) (c*cᴴ)

/-- A Hermitian matrix whose square is a projector is a cubic hop. -/
theorem cubic_of_projector (B : Matrix n n ℂ) (hB : B.IsHermitian)
    (hP : (B*B)*(B*B)=B*B) : B*B*B=B := by
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  have h4 : B*B*B*B=B*B := by simpa only [Matrix.mul_assoc] using hP
  have h6 : (B*B*B)*(B*B*B)=B*B := by
    calc _ = (B*B*B*B)*(B*B) := by noncomm_ring
         _ = B*B := by rw [h4, hP]
  calc
    _ = (B*B*B)*(B*B*B) - (B*B*B*B) - (B*B*B*B) + B*B := by
      simp only [conjTranspose_sub, conjTranspose_mul, hB.eq]
      noncomm_ring
    _ = 0 := by rw [h6,h4]; abel

def hop (c : Matrix n n ℂ) (h0 : c*c=0) (h1 : support c*support c=support c)
    (z : ℂ) (hz : z*star z=1) : Hop n :=
  ⟨matrix c z,hermitian c z,cubic_of_projector _ (hermitian c z)
    (by rw [square c h0 z hz]; exact h1)⟩

/-- Identity completion on 1-Pi, with a rotation on Pi. -/
theorem factor (c : Matrix n n ℂ) (h0 : c*c=0) (h1 : support c*support c=support c)
    (z : ℂ) (hz : z*star z=1) (t : ℝ) :
    rotate (hop c h0 h1 z hz) t =
      (1-support c) + support c*LocalUnitary.rotation (matrix c z) t := by
  have hc : support c*matrix c z=matrix c z := by
    rw [← square c h0 z hz]
    exact (hop c h0 h1 z hz).cubic
  simp only [rotate, ConfinedCarrier.axisStep, hop, square c h0 z hz,
    LocalUnitary.rotation, mul_add, Matrix.mul_smul, mul_one, hc]
  abel

/-- Full normalization is the Pi=1 special case of the same definition. -/
theorem factor_normalized (c : Matrix n n ℂ) (h0 : c*c=0)
    (h1 : support c*support c=support c) (hn : support c=1)
    (z : ℂ) (hz : z*star z=1) (t : ℝ) :
    rotate (hop c h0 h1 z hz) t = LocalUnitary.rotation (matrix c z) t := by
  rw [factor, hn]; simp

/-- Periodic spatial lift, with the same projector admission on the coefficient. -/
def periodicHop {X : Type*} [Fintype X] [DecidableEq X]
    (e : Equiv.Perm X) (c : Matrix n n ℂ) (h0 : c*c=0)
    (h1 : support c*support c=support c) : Hop (X × n) := by
  let d := e.permMatrix ℂ ⊗ₖ c
  have hd : d*d=0 := by simp [d, ← mul_kronecker_mul, h0]
  have hs : support d = (1 : Matrix X X ℂ) ⊗ₖ support c := by
    simp [support, d, conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_permMatrix, ← Matrix.permMatrix_mul, ← kronecker_add]
  have hp : support d*support d=support d := by
    rw [hs, ← mul_kronecker_mul, h1, one_mul]
  exact hop d hd hp 1 (by simp)

theorem periodicHop_matrix {X : Type*} [Fintype X] [DecidableEq X]
    (e : Equiv.Perm X) (c : Matrix n n ℂ) (h0 : c*c=0)
    (h1 : support c*support c=support c) :
    (periodicHop e c h0 h1).matrix = ConfinedWalk.truncHop (e.permMatrix ℂ) c := by
  simp [periodicHop, hop, matrix, ConfinedWalk.truncHop, conjTranspose_kronecker]

variable {R : Type*}
def symbol (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, support (c r)*support (c r)=support (c r))
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ) (t : ℝ) :=
  tick (fun r => hop (c r) (h0 r) (h1 r) (phase r) (hp r)) rate rs Q t

theorem symbol_unitary (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, support (c r)*support (c r)=support (c r))
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ)
    (hQ : ∀ t, Q t ∈ unitary _) (t : ℝ) :
    symbol c h0 h1 phase hp rate rs Q t ∈ unitary _ := tick_unitary _ _ _ _ hQ t

/-- The exact rest symbol, with every free seed and on-site parameter retained. -/
theorem rest_formula (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, support (c r)*support (c r)=support (c r))
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ) (t : ℝ) :
    symbol c h0 h1 (fun _ => 1) (fun _ => by simp) rate rs Q t=
      (rs.map fun r => rotate (hop (c r) (h0 r) (h1 r) 1 (by simp)) (rate r*(t/2))).prod * Q t *
      (rs.reverse.map fun r => rotate (hop (c r) (h0 r) (h1 r) 1 (by simp)) (rate r*(t/2))).prod := rfl

/-- This is self-adjoint splitting, not an assertion of antiunitary physical time reversal. -/
theorem symbol_reverse (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, support (c r)*support (c r)=support (c r))
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ)
    (hQ : ∀ t, (Q t)ᴴ=Q (-t)) (t : ℝ) :
    (symbol c h0 h1 phase hp rate rs Q t)ᴴ=symbol c h0 h1 phase hp rate rs Q (-t) :=
  tick_reverse _ _ _ _ hQ t


/-- The covariant class admits zero dynamical rates; a spin sign cannot fix its tick period. -/
theorem symbol_rate_zero (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, support (c r)*support (c r)=support (c r))
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rs : List R) (t : ℝ) :
    symbol c h0 h1 phase hp (fun _ => 0) rs (fun _ => 1) t=1 := by
  simp [symbol,AlignedWalk.tick,AlignedWalk.word,AlignedWalk.rotate,ConfinedCarrier.axisStep]

end PMAction.RootLinkSymbol
