import PMKAutomaton.ClockReferenceBoundary

/-!
# The certified rest vacuum does not supply a ticking local reference

The twelve exhibited rest modes have Hamiltonian eigenvalue zero. Their
Hamiltonian exponential fixes the entire vector exactly at every time,
not merely its complex ray. A complex global phase is not used as a clock.
The certified homogeneous two-stream reference field is also exactly fixed
by its existing discrete update. Neither stationary local snapshot can
encode an evolving phase. The independent phase coordinate in a controlled
root state is not part of that snapshot.

The existing NativeSplit.stationary_iff also fixes the homogeneous lifted
rest modes for its stated small nonzero split-tick interval, uniformly in
torus size. This does not identify each four-phase scheduling microstep with
a 43-tick clock, or prove completeness of these modes as physical initial states.
The per-site clock reading candidate is a new structure, not a consequence of stationarity.
-/
noncomputable section
namespace PMKAutomaton.VacuumClockAudit
open Matrix PMAction
open scoped Matrix.Norms.Operator

/-- Kernel states are fixed exactly by the Hamiltonian exponential. -/
theorem exponential_fixes_kernel {A : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix A A ℂ) (v : A → ℂ) (h : H *ᵥ v = 0) (z : ℂ) :
    NormedSpace.exp (z • H) *ᵥ v = v := by
  let E : Matrix A Unit ℂ := fun i _ => v i
  have he : H * E = E * (0 : Matrix Unit Unit ℂ) := by
    ext i j
    rw [Matrix.mul_zero]
    change (H *ᵥ v) i = 0
    exact congrFun h i
  have hx := RectangularEvolution.scaled H (0 : Matrix Unit Unit ℂ) E he z
  have hy : NormedSpace.exp (z • H) * E = E := by simpa using hx
  funext i
  exact congrArg (fun M => M i ()) hy

theorem rest_evolution_fixed (c : Fin 3) (wall record : Bool) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1/2) (z : ℂ) :
    NormedSpace.exp (z • NativeSector.nativeHamiltonian c p 0 0) *ᵥ
      OddReferenceSource.restMode c wall record = OddReferenceSource.restMode c wall record :=
  exponential_fixes_kernel _ _ (OddReferenceSource.rest_stationary c wall record p hp hp') z

/-- This includes a time-independent reader of any one coordinate of the mode. -/
theorem no_rest_phase_reader (c : Fin 3) (wall record : Bool) :
    ¬ ∃ read : (CarrierVacuumSector.Labels c → ℂ) → Bool,
      ∀ t : Fin 43, read (OddReferenceSource.restMode c wall record) =
        ClockedRootTrials.fire (true,false) t := by
  rintro ⟨read,h⟩
  have h0 := h 0
  have h1 := h 1
  simp [ClockedRootTrials.fire] at h0 h1
  exact Bool.noConfusion (h0.symm.trans h1)

/-- The existing finite-reference tick fixes the full field, hence each site. -/
theorem reference_tick_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (o : X) (e : Equiv.Perm X) (r : Fin 2 → ℂ) :
    RootCarrierWalk.update o e *ᵥ NativeReferenceBackground.referenceField r =
      NativeReferenceBackground.referenceField (X := X) r :=
  NativeReferenceBackground.referenceField_fixed o e r

/-- Homogeneous native field with the certified coordinate rest seed. -/
def restField (c : Fin 3) (n : ℕ) (wall record : Bool) :
    NativeSplit.Lat n × CarrierVacuumSector.Labels c → ℂ :=
  NativeSplit.emb c *ᵥ (fun q => OddReferenceSource.wallCoordinate wall record q.2)

/-- Each site's native amplitudes are precisely the original rest mode. -/
theorem restField_at (c : Fin 3) (n : ℕ) (wall record : Bool)
    (x : NativeSplit.Lat n) (i : CarrierVacuumSector.Labels c) :
    restField c n wall record (x,i) = OddReferenceSource.restMode c wall record i := by
  simp only [restField,NativeSplit.emb,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single x]
  · simp [OddReferenceSource.restMode,Matrix.mulVec,dotProduct]
  · intro y _ hy; simp [Matrix.one_apply,hy,Ne.symm hy]
  · simp

/-- Exact discrete split-tick stationarity within the upstream theorem's
uniform small-tick interval. No claim about its separate scheduling microsteps. -/
theorem split_rest_fixed (c : Fin 3) (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (wall record : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ τ : ℝ, τ ≠ 0 → |τ| < δ →
      NativeSplit.updateN c p (SplitUpdate.axisShift (n+1)) τ *ᵥ restField c n wall record =
        restField c n wall record := by
  obtain ⟨δ,hδ,h⟩ := NativeSplit.stationary_iff (c := c) hp hp'
  refine ⟨δ,hδ,fun n τ hτ ht => ?_⟩
  have hr : (NativeSplit.emb c)ᴴ *ᵥ restField c n wall record =
      (fun q => OddReferenceSource.wallCoordinate wall record q.2) := by
    unfold restField
    rw [Matrix.mulVec_mulVec,NativeSplit.emb_isometry,Matrix.one_mulVec]
  have ho : NativeSplit.Odd n (restField c n wall record) := by
    unfold NativeSplit.Odd
    rw [hr]
    rfl
  apply (h n τ hτ ht _ ho).mpr
  refine ⟨OddReferenceSource.wallCoordinate wall record,?_,hr⟩
  change ConcreteFermion.hamiltonian 0 0 *ᵥ _ = 0
  rw [ConcreteFermion.kernel_coordinates]
  cases wall <;> cases record <;>
    norm_num [OddReferenceSource.wallCoordinate,OddReferenceSource.axis,Pi.single_apply]

end PMKAutomaton.VacuumClockAudit
