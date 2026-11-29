import PMAction.AlignedWalk
import PMAction.SignedSpectrum

/-!
# Momentum factors and the exact conditional rest-energy link

These factors reuse the native Clifford coefficients. The map from a root
to a Clifford direction and its Fourier phase is explicit input. Full
clock-group covariance of that map is not inferred from equal scalar weights.
The symmetric order differs from the old ordered cubic split at finite tick.

At zero momentum every Clifford hop is beta8. Symmetric beta compensation
around the existing wall coin then gives exactly wallCoin(wallRate*t).
Its zero modes supply an actual stationary reference, and its active modes
have phases exp(plus or minus i*wallRate*t). This is an explicit operator family,
not selection of the compensation, wallRate, or a physical particle sector.
The half-gap match requires wallRate*t=centeredRate(p) and a phase branch.
-/
noncomputable section
namespace PMAction.AlignedRestPhase
open Matrix AlignedWalk ConcreteFermion RotationAlgebra
open scoped Matrix.Norms.Operator

variable {R : Type*}

/-- The existing native directional symbol as a normalized hop. -/
def momentumHop (j : Fin 3) (q : ℝ) : Hop Sites :=
  ⟨WilsonSplit.directionSymbol j q, VacuumIteration.direction_hermitian j q,
    by rw [VacuumIteration.direction_square, one_mul]⟩

def symbol (direction : R → Fin 3) (phase : R → ℝ) (rate : R → ℝ)
    (rs : List R) (Q : ℝ → Matrix Sites Sites ℂ) (t : ℝ) : Matrix Sites Sites ℂ :=
  tick (fun r => momentumHop (direction r) (phase r)) rate rs Q t

theorem symbol_unitary (direction : R → Fin 3) (phase : R → ℝ) (rate : R → ℝ)
    (rs : List R) (Q : ℝ → Matrix Sites Sites ℂ)
    (hQ : ∀ t, Q t ∈ unitary (Matrix Sites Sites ℂ)) (t : ℝ) :
    symbol direction phase rate rs Q t ∈ unitary (Matrix Sites Sites ℂ) :=
  tick_unitary _ _ _ _ hQ t

/-- Product formula when the rest hops share an involution. -/
theorem rotation_word {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B*B=1) (rate : R → ℝ) (rs : List R) (t : ℝ) :
    (rs.map fun r => LocalUnitary.rotation B (rate r*t)).prod =
      LocalUnitary.rotation B ((rs.map rate).sum*t) := by
  induction rs with
  | nil => simp [rotation_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, rotation_add B hB]
    congr 1
    ring

theorem rest_word (direction : R → Fin 3) (rate : R → ℝ) (rs : List R) (t : ℝ) :
    word (fun r => momentumHop (direction r) 0) rate rs t =
      VacuumSplit.rotation ((rs.map rate).sum*t) := by
  have hf (r) : rotate (momentumHop (direction r) 0) (rate r*t) =
      LocalUnitary.rotation VacuumSplit.beta8 (rate r*t) := by
    rw [rotate_of_square _ (VacuumIteration.direction_square _ _)]
    rw [show (momentumHop (direction r) 0).matrix=VacuumSplit.beta8 from
      VacuumSplit.direction_zero _]
  simp only [word, hf]
  exact rotation_word _ VacuumSplit.beta8_square rate rs t

/-- Symmetric beta compensation of any supplied on-site path. -/
def compensatedCoin (totalRate : ℝ) (central : ℝ → Matrix Sites Sites ℂ) (t : ℝ) :=
  VacuumSplit.rotation (-(totalRate*t/2))*central t*VacuumSplit.rotation (-(totalRate*t/2))

theorem compensatedCoin_unitary (totalRate : ℝ) (central : ℝ → Matrix Sites Sites ℂ)
    (hc : ∀ t, central t ∈ unitary (Matrix Sites Sites ℂ)) (t : ℝ) :
    compensatedCoin totalRate central t ∈ unitary (Matrix Sites Sites ℂ) :=
  (unitary _).mul_mem ((unitary _).mul_mem (VacuumSplit.rotation_unitary _)
    (hc t)) (VacuumSplit.rotation_unitary _)

/-- Exact rest matrix, before choosing its on-site generator or eigenbasis. -/
theorem rest_symbol_for_coin (direction : R → Fin 3) (rate : R → ℝ) (rs : List R)
    (central : ℝ → Matrix Sites Sites ℂ) (t : ℝ) :
    symbol direction (fun _ => 0) rate rs (compensatedCoin (rs.map rate).sum central) t=central t := by
  simp only [symbol, tick, rest_word, List.map_reverse, List.sum_reverse, compensatedCoin]
  have hi : VacuumSplit.rotation ((rs.map rate).sum*(t/2)) *
      VacuumSplit.rotation (-((rs.map rate).sum*t/2))=1 := by
    unfold VacuumSplit.rotation
    rw [rotation_add _ VacuumSplit.beta8_square]
    convert rotation_zero VacuumSplit.beta8 using 1 <;> ring
  have hi' : VacuumSplit.rotation (-((rs.map rate).sum*t/2)) *
      VacuumSplit.rotation ((rs.map rate).sum*(t/2))=1 := mul_eq_one_comm.mp hi
  calc
    _ = (VacuumSplit.rotation ((rs.map rate).sum*(t/2))*
      VacuumSplit.rotation (-((rs.map rate).sum*t/2))) * central t *
      (VacuumSplit.rotation (-((rs.map rate).sum*t/2))*
      VacuumSplit.rotation ((rs.map rate).sum*(t/2))) := by noncomm_ring
    _ = _ := by rw [hi, hi', one_mul, mul_one]


/-- Existing wall dynamics. wallRate scales the wall link, not the detuning beta term. -/
def restCoin (totalRate wallRate : ℝ) : ℝ → Matrix Sites Sites ℂ :=
  compensatedCoin totalRate (fun t => VacuumSplit.wallCoin (wallRate*t))

theorem restCoin_unitary (totalRate wallRate t : ℝ) :
    restCoin totalRate wallRate t ∈ unitary (Matrix Sites Sites ℂ) :=
  compensatedCoin_unitary _ _ (fun _ => VacuumSplit.wallCoin_unitary _) t

theorem rest_symbol (direction : R → Fin 3) (rate : R → ℝ) (rs : List R)
    (wallRate t : ℝ) :
    symbol direction (fun _ => 0) rate rs (restCoin (rs.map rate).sum wallRate) t=
      VacuumSplit.wallCoin (wallRate*t) :=
  rest_symbol_for_coin direction rate rs _ t

/-- Kernel modes remain fixed in the assembled rest family. -/
theorem rest_vacuum (direction : R → Fin 3) (rate : R → ℝ) (rs : List R)
    (wallRate t : ℝ) (v : Sites → ℂ) (hv : VacuumSplit.wall*ᵥv=0) :
    symbol direction (fun _ => 0) rate rs (restCoin (rs.map rate).sum wallRate) t *ᵥv=v := by
  rw [rest_symbol]
  rw [← VacuumSplit.origin_update]
  exact VacuumSplit.vacuum_preserved _ v hv

/-- General eigenmode functional calculus, including the stationary reference. -/
theorem exponential_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (v : n → ℂ) (E z : ℂ) (hv : H*ᵥv=E • v) :
    NormedSpace.exp (z • H)*ᵥv=Complex.exp (z*E) • v := by
  let A : Matrix n n ℂ := fun i _ => v i
  have he : H*A=A*(Matrix.diagonal fun _ : n => E) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (H*ᵥv) i = v i*E
    rw [hv]
    simp [mul_comm]
  have h := RectangularEvolution.scaled H (Matrix.diagonal fun _ : n => E) A he z
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal] at h
  have hdiag : NormedSpace.exp (z • fun _ : n => E) = fun _ => Complex.exp (z*E) := by
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rfl
  rw [hdiag] at h
  funext i
  have hi := congrArg (fun M : Matrix n n ℂ => M i i) h
  rw [Matrix.mul_diagonal] at hi
  change (NormedSpace.exp (z • H)*ᵥv) i = Complex.exp (z*E)*v i
  change (NormedSpace.exp (z • H)*ᵥv) i = v i*Complex.exp (z*E) at hi
  simpa only [mul_comm] using hi

/-- Active wall energies E=+1 and E=-1 have opposite phases and one rest magnitude. -/
theorem rest_eigenphase (direction : R → Fin 3) (rate : R → ℝ) (rs : List R)
    (wallRate t E : ℝ) (v : Sites → ℂ) (hv : VacuumSplit.wall*ᵥv=(E : ℂ) • v) :
    symbol direction (fun _ => 0) rate rs (restCoin (rs.map rate).sum wallRate) t *ᵥv=
      Complex.exp ((-Complex.I*(wallRate*t : ℝ))*E) • v := by
  rw [rest_symbol, VacuumSplit.wallCoin]
  exact exponential_eigenvector _ _ _ _ hv

/-- Actual free-detuning rest operator. The parameter is not selected here. -/
def detunedCoin (totalRate delta : ℝ) : ℝ → Matrix Sites Sites ℂ :=
  compensatedCoin totalRate (fun t => NormedSpace.exp ((-Complex.I*(t : ℂ)) • hamiltonian 0 delta))

theorem detunedCoin_unitary (totalRate delta t : ℝ) :
    detunedCoin totalRate delta t ∈ unitary (Matrix Sites Sites ℂ) :=
  compensatedCoin_unitary _ _ (fun t => VacuumSplit.exp_unitary _ (hamiltonian_hermitian _ _) t) t

theorem detuned_rest (direction : R → Fin 3) (rate : R → ℝ) (rs : List R) (delta t : ℝ) :
    symbol direction (fun _ => 0) rate rs (detunedCoin (rs.map rate).sum delta) t=
      NormedSpace.exp ((-Complex.I*(t : ℂ)) • hamiltonian 0 delta) :=
  rest_symbol_for_coin direction rate rs _ t

/-- Exact detuned rest phases for each existing Hamiltonian eigenmode. -/
theorem detuned_rest_eigenphase (direction : R → Fin 3) (rate : R → ℝ) (rs : List R)
    (delta t E : ℝ) (v : Sites → ℂ) (hv : hamiltonian 0 delta*ᵥv=(E : ℂ) • v) :
    symbol direction (fun _ => 0) rate rs (detunedCoin (rs.map rate).sum delta) t*ᵥv=
      Complex.exp ((-Complex.I*(t : ℂ))*E) • v := by
  rw [detuned_rest]
  exact exponential_eigenvector _ _ _ _ hv

/-- Principal magnitude of a unit eigenvalue, relative to the fixed eigenvalue one. -/
def eigenphase (z : ℂ) : ℝ := Real.arccos z.re

theorem active_rest_phase (theta : ℝ) :
    eigenphase (Complex.exp (-Complex.I*(theta : ℂ))) = TwoStreamDispersion.restPhase theta := by
  simp [eigenphase, TwoStreamDispersion.restPhase, Complex.exp_re, mul_comm]

/-- Two supplied energy eigenphases have this exact relative phase.
A physical vacuum mode and a positive excitation sector are separate data. -/
theorem relative_eigenphase (E Evac t : ℝ) :
    eigenphase (Complex.exp ((-Complex.I*(t : ℂ))*E)*
      star (Complex.exp ((-Complex.I*(t : ℂ))*Evac))) =
      TwoStreamDispersion.restPhase (t*(E-Evac)) := by
  have he : Complex.exp ((-Complex.I*(t : ℂ))*E)*
      star (Complex.exp ((-Complex.I*(t : ℂ))*Evac)) =
      Complex.exp (-Complex.I*((t*(E-Evac) : ℝ) : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    push_cast
    ring
  rw [he, active_rest_phase]

/-- Principal branch bound for every eigenvalue of every assembled symbol.
The eigenmode and its stationary reference still have to be identified. -/
theorem line_phase_bound (z : ℂ) :
    43*eigenphase z ≤ PMSubstrate.capacityTerm PMSubstrate.baseline := by
  have h := Real.arccos_le_pi z.re
  change 43*Real.arccos z.re ≤ Real.pi*43
  linarith

/-- Exact separation of wrapping, parameter mismatch and classical Kac error. -/
theorem half_gap_decomposition (theta p : ℝ) :
    TwoStreamDispersion.restPhase theta-p =
      (TwoStreamDispersion.restPhase theta-theta) +
      (theta-RestPhaseBridge.centeredRate p) + (RestPhaseBridge.centeredRate p-p) := by ring

/-- On the unwrapped positive branch, the only extra error is the parameter mismatch. -/
theorem half_gap_error (theta p : ℝ) (h0 : 0 ≤ theta) (hpi : theta ≤ Real.pi)
    (hp : 0 ≤ p) (hp1 : p < 1/2) :
    |TwoStreamDispersion.restPhase theta-p| ≤
      |theta-RestPhaseBridge.centeredRate p|+2*p^2/(1-2*p) := by
  rw [TwoStreamDispersion.rest_phase_eq _ h0 hpi]
  have h := RestPhaseBridge.kac_error p hp hp1
  rw [RestPhaseBridge.mean_event_cost] at h
  calc
    |theta-p| = |(theta-RestPhaseBridge.centeredRate p)+(RestPhaseBridge.centeredRate p-p)| := by congr 1; ring
    _ ≤ |theta-RestPhaseBridge.centeredRate p|+|RestPhaseBridge.centeredRate p-p| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg h.1]; linarith [h.2]

/-- A literal half-gap match closes the rest-phase bridge on this branch. -/
theorem half_gap_match (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1/2)
    (hpi : RestPhaseBridge.centeredRate p ≤ Real.pi) :
    TwoStreamDispersion.restPhase (RestPhaseBridge.centeredRate p)=RestPhaseBridge.centeredRate p ∧
      0 ≤ TwoStreamDispersion.restPhase (RestPhaseBridge.centeredRate p)-p ∧
      TwoStreamDispersion.restPhase (RestPhaseBridge.centeredRate p)-p ≤ 2*p^2/(1-2*p) := by
  have h := RestPhaseBridge.kac_error p hp hp1
  rw [RestPhaseBridge.mean_event_cost] at h
  have h0 : 0 ≤ RestPhaseBridge.centeredRate p := le_trans hp (by linarith [h.1])
  rw [TwoStreamDispersion.rest_phase_eq _ h0 hpi]
  exact ⟨rfl,h⟩

end PMAction.AlignedRestPhase
