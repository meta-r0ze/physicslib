import PersistenceMechanics.PillarNecessity
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Unitary Protocol and Governor

The scalar two-component Hermitian generator has real drives a,b and a
complex coupling J. For unequal drives, its uncoupled continuous-time
relative phase winds with angular rate -(a-b). No mixed state has a constant
component ratio for all real times. This is phase decoherence, not decay of
norm or an assertion of unbounded Euclidean state distance. Tick-only phase
observations can alias a nonzero frequency and need not detect this winding.

For J nonzero every nonzero eigenvector occupies both components. Its common
phase evolution locks the relative ratio. This asserts coherence of eigenmodes,
not convergence of arbitrary states to eigenmodes and not the real dissipative
averaging recurrence of Pillars.protocol_coheres. The eigenmode formula is the
solution of the constant-generator Schrodinger equation on that eigenvector.

A unitary evolution conserves the positive norm-squared of any nonzero state.
Consequently its multiplicative norm gain is exactly one and cannot exhibit
Pillars.runaway. Generic Governor follows when the Model's feedback observable
is identified with this norm reading; that application reading is explicit.
-/
noncomputable section
namespace PersistenceMechanics.UnitaryPillars
open Matrix

def generator (a b : ℝ) (J : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
 !![(a:ℂ), J; star J, (b:ℂ)]

theorem generator_hermitian (a b : ℝ) (J : ℂ) : (generator a b J).IsHermitian := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [generator, Matrix.conjTranspose_apply]

/-- Both components of a nonzero scalar-coupled eigenmode are occupied. -/
theorem coupled_both (a b : ℝ) (J E : ℂ) (v : Fin 2 → ℂ)
    (hJ : J ≠ 0) (hv : v ≠ 0) (he : generator a b J *ᵥ v = E • v) :
    v 0 ≠ 0 ∧ v 1 ≠ 0 := by
 have h0 := congrFun he 0
 have h1 := congrFun he 1
 simp [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
 constructor
 · intro hz
   have hz1 : v 1=0 := (mul_eq_zero.mp (by simpa [hz] using h0)).resolve_left hJ
   apply hv
   ext i
   fin_cases i <;> simp [hz,hz1]
 · intro hz
   have hz0 : v 0=0 := (mul_eq_zero.mp (by simpa [hz] using h1)).resolve_left
     (by simpa using hJ : star J ≠ 0)
   apply hv
   ext i
   fin_cases i <;> simp [hz,hz0]

/-- Unequal uncoupled drives admit no mixed eigenvector. -/
theorem uncoupled_no_mixed_eigenvector (a b : ℝ) (hab : a ≠ b)
    (E : ℂ) (v : Fin 2 → ℂ) (he : generator a b 0 *ᵥ v = E • v) :
    ¬ (v 0 ≠ 0 ∧ v 1 ≠ 0) := by
 rintro ⟨h0,h1⟩
 have ha := congrFun he 0
 have hb := congrFun he 1
 simp [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ha hb
 have haE : (a:ℂ)=E := ha.resolve_right h0
 have hbE : (b:ℂ)=E := hb.resolve_right h1
 exact hab (Complex.ofReal_injective (haE.trans hbE.symm))

/-- A ratio fixed for all real times, expressed without division. -/
def LockedRatio (v : ℝ → Fin 2 → ℂ) : Prop :=
 ∀ t, v t 0 * v 0 1 = v t 1 * v 0 0

def eigenmode (E : ℝ) (v : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
 fun j => Complex.exp (-Complex.I*((E*t:ℝ):ℂ))*v j

theorem eigenmode_locked (E : ℝ) (v : Fin 2 → ℂ) : LockedRatio (eigenmode E v) := by
 intro t
 simp only [eigenmode, mul_zero, Complex.ofReal_zero, neg_mul, mul_zero, Complex.exp_zero,
   one_mul]
 ring

/-- Coherent mixed eigenmodes of the Hermitian scalar-coupled generator.
The common phase evolution is locked; no relaxation claim is made. -/
theorem coupled_eigenmode_coherent (a b E : ℝ) (J : ℂ) (v : Fin 2 → ℂ)
    (hJ : J ≠ 0) (hv : v ≠ 0) (he : generator a b J *ᵥ v = (E:ℂ) • v) :
    (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ LockedRatio (eigenmode E v) :=
 ⟨coupled_both a b J E v hJ hv he, eigenmode_locked E v⟩

/-- Exact continuous-time uncoupled flow. -/
def uncoupled (a b : ℝ) (v : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
 ![Complex.exp (-Complex.I*((a*t:ℝ):ℂ))*v 0,
   Complex.exp (-Complex.I*((b*t:ℝ):ℂ))*v 1]

theorem relative_winding (a b : ℝ) (v : Fin 2 → ℂ) (t : ℝ) :
    uncoupled a b v t 0 * uncoupled a b v 0 1 =
      Complex.exp (-Complex.I*(((a-b)*t:ℝ):ℂ)) *
        (uncoupled a b v t 1 * uncoupled a b v 0 0) := by
 have hx : Complex.exp (-Complex.I*(((a-b)*t:ℝ):ℂ)) *
     Complex.exp (-Complex.I*((b*t:ℝ):ℂ)) =
     Complex.exp (-Complex.I*((a*t:ℝ):ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
 simp only [uncoupled, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
   mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
 linear_combination -(v 0*v 1)*hx

theorem uncoupled_not_locked (a b : ℝ) (hab : a ≠ b) (v : Fin 2 → ℂ)
    (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) : ¬ LockedRatio (uncoupled a b v) := by
 intro hl
 let t := Real.pi/(a-b)
 have ht : (a-b)*t = Real.pi := by dsimp [t]; field_simp
 have hw := relative_winding a b v t
 have hp : Complex.exp (-Complex.I*(((a-b)*t:ℝ):ℂ)) = -1 := by
  rw [ht, show -Complex.I*(Real.pi:ℂ) = -((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_neg_pi_mul_I]
 rw [hp, hl t] at hw
 have hn : uncoupled a b v t 1 * uncoupled a b v 0 0 ≠ 0 := by
  simpa [uncoupled] using mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero (-Complex.I*((b*t:ℝ):ℂ))) h1) h0
 apply hn
 linear_combination (1/2:ℂ)*hw

/-- The canonical finite-dimensional unitary inner-product identity. -/
theorem unitary_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hu : U ∈ unitary (Matrix ι ι ℂ)) (v : ι → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
 have h : Uᴴ*U=1 := hu.1
 rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

theorem norm_conserved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ℕ → Matrix ι ι ℂ) (v : ℕ → ι → ℂ)
    (hu : ∀ t, U t ∈ unitary (Matrix ι ι ℂ))
    (hs : ∀ t, v (t+1)=U t *ᵥ v t) :
    ∀ t, (star (v t) ⬝ᵥ v t).re = (star (v 0) ⬝ᵥ v 0).re := by
 intro t
 induction t with
 | zero => rfl
 | succ t ih => rw [hs, unitary_inner _ (hu t)]; exact ih

/-- A positive norm reading determines the multiplicative gain uniquely. -/
theorem gain_exactly_one (q gain : ℝ) (hq : 0 < q) (h : q = gain*q) : gain=1 := by
 nlinarith

/-- Norm-conserving feedback closes generic Governor; the feedback reading
is hf. This does not modify the generic real drift model's other fields. -/
theorem feedback_governor {E : Type*} [NormedAddCommGroup E] {P : Type*}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : PillarNecessity.Model E P)
    (U : ℕ → Matrix ι ι ℂ) (v : ℕ → ι → ℂ)
    (hu : ∀ t, U t ∈ unitary (Matrix ι ι ℂ))
    (hs : ∀ t, v (t+1)=U t *ᵥ v t)
    (hf : ∀ t, (m.trace t).feedback=(star (v t) ⬝ᵥ v t).re) :
    PillarNecessity.Governor m := by
 by_cases hc : m.capped=true
 · exact Or.inl hc
 · right
   have hz : m.capped=false := Bool.eq_false_iff.mpr hc
   have he : (m.trace 1).feedback=m.gain*(m.trace 0).feedback := by
    simpa [hz] using m.feedback_step 0
   have hn : (m.trace 1).feedback=(m.trace 0).feedback := by
    rw [hf,hf]
    exact norm_conserved U v hu hs 1
   have hg := gain_exactly_one _ m.gain m.feedback_initial (hn.symm.trans he)
   rw [hg]

theorem no_runaway {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ℕ → Matrix ι ι ℂ) (v : ℕ → ι → ℂ)
    (hu : ∀ t, U t ∈ unitary (Matrix ι ι ℂ))
    (hs : ∀ t, v (t+1)=U t *ᵥ v t) :
    ¬ (∀ B : ℝ, ∃ t, B < (star (v t) ⬝ᵥ v t).re) := by
 intro h
 obtain ⟨t,ht⟩ := h ((star (v 0) ⬝ᵥ v 0).re)
 rw [norm_conserved U v hu hs t] at ht
 exact (lt_irrefl _ ht)


/-! ## Unitary Protocol as a pillar

`PillarNecessity.Exchange` reads Protocol as a real averaging gain between two replicas. A unitary
substrate couples its two components through a Hermitian generator instead. `UnitaryProtocol` is
that reading: unequal drives, a coupling `J`, a state on both components, and its exact flow, which
is the uncoupled flow when `J = 0`. Coherence is a locked ratio. `unitary_protocol_necessary`: a
coherent unitary Protocol has `J != 0`. It is a `PillarNecessity.ProtocolReading`, so
`PillarNecessity.six_necessary` applies to `Model E UnitaryProtocol` unchanged. -/

/-- A two-component unitary Protocol reading. -/
structure UnitaryProtocol where
  a : ℝ
  b : ℝ
  different : a ≠ b
  J : ℂ
  v : Fin 2 → ℂ
  both : v 0 ≠ 0 ∧ v 1 ≠ 0
  flow : ℝ → Fin 2 → ℂ
  flow_uncoupled : J = 0 → flow = uncoupled a b v

/-- The components stay together: a locked ratio for all times. -/
def UnitaryProtocol.Coherent (p : UnitaryProtocol) : Prop := LockedRatio p.flow

/-- **Unitary Protocol is necessary.** Without coupling, unequal drives wind a two-component state
apart. -/
theorem unitary_protocol_necessary (p : UnitaryProtocol) (h : p.Coherent) : p.J ≠ 0 := by
  intro hJ
  have hf := p.flow_uncoupled hJ
  unfold UnitaryProtocol.Coherent at h
  rw [hf] at h
  exact uncoupled_not_locked p.a p.b p.different p.v p.both.1 p.both.2 h

instance : PillarNecessity.ProtocolReading UnitaryProtocol where
  Coherent := UnitaryProtocol.Coherent
  Present p := p.J ≠ 0
  necessary := unitary_protocol_necessary

end PersistenceMechanics.UnitaryPillars
