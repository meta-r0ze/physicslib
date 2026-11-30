import PMAction.AlignedRestPhase

/-!
# Exact normalized-link Fourier symbols

A unit-modulus lattice character gives a Hermitian involution from a
normalized nilpotent directed link. Its rotation is the existing cubic
completion. These formulas apply to every covariant seed family. They do
not select its seeds, on-site path, spatial slice or eigenvalue branch.
The rest matrix is a finite ordered product of the link sums c+c-adjoint.
A common rest involution simplifies that product. General seeds need not
have a common rest involution or a Dirac tangent.
-/
noncomputable section
namespace PMAction.RootLinkSymbol
open Matrix AlignedWalk
variable {n : Type*} [Fintype n] [DecidableEq n]

def matrix (c : Matrix n n ℂ) (z : ℂ) := z • c+star z • cᴴ

theorem hermitian (c : Matrix n n ℂ) (z : ℂ) : (matrix c z).IsHermitian := by
  change (matrix c z)ᴴ=matrix c z
  simp [matrix,conjTranspose_smul,RCLike.star_def,add_comm]

theorem square (c : Matrix n n ℂ) (h0 : c*c=0) (h1 : c*cᴴ+cᴴ*c=1)
    (z : ℂ) (hz : z*star z=1) : matrix c z*matrix c z=1 := by
  have hh : cᴴ*cᴴ=0 := by rw [← conjTranspose_mul,h0,conjTranspose_zero]
  have hz' : star z*z=1 := by simpa only [mul_comm] using hz
  simp only [matrix,add_mul,mul_add,smul_mul_smul_comm,h0,hh,smul_zero,
    zero_add,add_zero,hz,hz',one_smul]
  simpa only [add_comm] using h1

def hop (c : Matrix n n ℂ) (h0 : c*c=0) (h1 : c*cᴴ+cᴴ*c=1)
    (z : ℂ) (hz : z*star z=1) : Hop n :=
  ⟨matrix c z,hermitian c z,by rw [square c h0 h1 z hz,one_mul]⟩

theorem factor (c : Matrix n n ℂ) (h0 : c*c=0) (h1 : c*cᴴ+cᴴ*c=1)
    (z : ℂ) (hz : z*star z=1) (t : ℝ) :
    rotate (hop c h0 h1 z hz) t=LocalUnitary.rotation (matrix c z) t :=
  rotate_of_square _ (square c h0 h1 z hz) t

variable {R : Type*}
def symbol (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, c r*(c r)ᴴ+(c r)ᴴ*c r=1)
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ) (t : ℝ) :=
  tick (fun r => hop (c r) (h0 r) (h1 r) (phase r) (hp r)) rate rs Q t

theorem symbol_unitary (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, c r*(c r)ᴴ+(c r)ᴴ*c r=1)
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ)
    (hQ : ∀ t, Q t ∈ unitary _) (t : ℝ) :
    symbol c h0 h1 phase hp rate rs Q t ∈ unitary _ := tick_unitary _ _ _ _ hQ t

/-- The exact rest symbol, with every free seed and on-site parameter retained. -/
theorem rest_formula (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, c r*(c r)ᴴ+(c r)ᴴ*c r=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ) (t : ℝ) :
    symbol c h0 h1 (fun _ => 1) (fun _ => by simp) rate rs Q t=
      (rs.map fun r => LocalUnitary.rotation (c r+(c r)ᴴ) (rate r*(t/2))).prod * Q t *
      (rs.reverse.map fun r => LocalUnitary.rotation (c r+(c r)ᴴ) (rate r*(t/2))).prod := by
  simp only [symbol,tick,word,factor,matrix,star_one,one_smul]

/-- This is self-adjoint splitting, not an assertion of antiunitary physical time reversal. -/
theorem symbol_reverse (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, c r*(c r)ᴴ+(c r)ᴴ*c r=1)
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : R → ℝ) (rs : List R) (Q : ℝ → Matrix n n ℂ)
    (hQ : ∀ t, (Q t)ᴴ=Q (-t)) (t : ℝ) :
    (symbol c h0 h1 phase hp rate rs Q t)ᴴ=symbol c h0 h1 phase hp rate rs Q (-t) :=
  tick_reverse _ _ _ _ hQ t


/-- The covariant class admits zero dynamical rates; a spin sign cannot fix its tick period. -/
theorem symbol_rate_zero (c : R → Matrix n n ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, c r*(c r)ᴴ+(c r)ᴴ*c r=1)
    (phase : R → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rs : List R) (t : ℝ) :
    symbol c h0 h1 phase hp (fun _ => 0) rs (fun _ => 1) t=1 := by
  simp [symbol,AlignedWalk.tick,AlignedWalk.word,AlignedWalk.rotate,ConfinedCarrier.axisStep]

end PMAction.RootLinkSymbol
