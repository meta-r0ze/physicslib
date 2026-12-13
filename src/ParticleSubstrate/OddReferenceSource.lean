import ParticleSubstrate.OpenHandoff
import E8Action.StateIdentification

/-! Antipodal-odd record-port sources and conditional incoming supply.
The four internal coordinate modes encode live/record ports, not spacetime
Dirac components. Root-word lengths are certificates, not minimum prices.
`wallCoordinate` is a separate spacetime basis witness; it is not identified
with a carrier coordinate. TypedModes keeps these factors independent.
The rest line hamiltonian 0 δ is the aligned-root line at rest (`RootFermion.root_rest`). -/

noncomputable section
namespace ParticleSubstrate.OddReferenceSource

open Matrix E8Action
open scoped Matrix.Norms.Operator

abbrev Carrier := ActualRootRepair.C

theorem basis_label_not_odd (a : Carrier) :
    NativeSector.N 0 *ᵥ Pi.single a (1 : ℂ) ≠ -(Pi.single a 1) := by
  intro h
  have atSeed := congrFun h a
  rw [Matrix.permMatrix_mulVec] at atSeed
  simp [Function.comp_apply, CarrierParity.no_fixed_antipode] at atSeed

/-- Parity-preserving controls cannot turn an odd carrier into the
single-label seed or the single-label record. -/
theorem no_basis_from_odd (U : Matrix Carrier Carrier ℂ)
    (hU : U * NativeSector.N 0 = NativeSector.N 0 * U)
    (ψ : Carrier → ℂ) (hψ : NativeSector.N 0 *ᵥ ψ = -ψ) (a : Carrier) :
    U *ᵥ ψ ≠ Pi.single a 1 := by
  intro h
  apply basis_label_not_odd a
  rw [← h, Matrix.mulVec_mulVec, ← hU, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_neg]

/-- In particular the checked orthogonal-root phase family cannot load
a carrier basis label from an odd source, at any choice of phase times. -/
theorem root_phase_word_no_basis (p : ℝ) (word : List (Fin 4 × ℝ))
    (ψ : Carrier → ℂ) (hψ : NativeSector.N 0 *ᵥ ψ = -ψ) (a : Carrier) :
    (word.map (fun j => RootTransferPhase.phase (OrthogonalRootPhase.event 0 j.1) p j.2)).prod *ᵥ ψ
      ≠ Pi.single a 1 := by
  apply no_basis_from_odd _ _ ψ hψ a
  induction word with
  | nil => simp
  | cons j tail ih =>
    simp only [List.map_cons, List.prod_cons]
    exact NativeSector.comm_mul (NativeSector.phase_commute 0 j.1 p j.2) ih

/-- The two rest axes are 0 and 1 on the first wall, and 2 and 3 on the second. -/
def axis (wall record : Bool) : Fin 4 :=
  if wall then (if record then 3 else 2) else (if record then 1 else 0)

def coordinateSeed (wall record : Bool) : Fin 4 → ℂ := Pi.single (axis wall record) 1

def localMode (c : Fin 3) (wall record : Bool) : CarrierEvents.Carrier c → ℂ :=
  CarrierParity.embedding c *ᵥ coordinateSeed wall record

def wallCoordinate (wall record : Bool) : ConcreteFermion.Sites → ℂ :=
  Pi.single (if wall then Sum.inr (axis wall record) else Sum.inl (axis wall record)) 1

theorem coordinate_stationary (wall record : Bool) :
    ConcreteFermion.hamiltonian 0 0 *ᵥ wallCoordinate wall record = 0 := by
  rw [ConcreteFermion.kernel_coordinates]
  cases wall <;> cases record <;> norm_num [wallCoordinate, axis, Pi.single_apply]

/-- The existing reflections in e₀−e₁ and e₂−e₃ supply the loading operations. -/
def loadingRoot (c : Fin 3) (wall : Bool) : Equiv.Perm (CarrierEvents.Carrier c) :=
  OrthogonalRootPhase.event c (if wall then 2 else 0)

theorem load_record_coordinate (c : Fin 3) (wall record : Bool) :
    (loadingRoot c wall).permMatrix ℂ *ᵥ localMode c wall record =
      localMode c wall (!record) := by
  unfold localMode loadingRoot
  rw [Matrix.mulVec_mulVec, OrthogonalRootPhase.intertwining, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  cases wall <;> cases record <;> fin_cases i <;>
    norm_num [coordinateSeed, axis, OrthogonalRootPhase.R, OrthogonalRootPhase.realMatrix,
      Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply]


/-- Distinct internal record-coordinate witnesses; no physical rest Hamiltonian
is imposed on these carrier coordinates. -/
theorem record_modes_distinct (c : Fin 3) (wall : Bool) :
 localMode c wall false≠localMode c wall true := by
 intro h
 have hc := congrArg (fun ψ=>(CarrierParity.embedding c)ᴴ*ᵥψ) h
 simp only [localMode,Matrix.mulVec_mulVec,CarrierParity.isometry,Matrix.one_mulVec] at hc
 cases wall
 · have hx := congrFun hc (0:Fin 4)
   norm_num [coordinateSeed,axis,Pi.single_apply] at hx
 · have hx := congrFun hc (2:Fin 4)
   norm_num [coordinateSeed,axis,Pi.single_apply] at hx

/-- The normalized odd reference in the first wall's existing record ports. -/
def oddReference : Fin 2 → ℂ := (2 * CarrierParity.scale) • ![1, -1]

private theorem outside_moving_axes : ∀ v : Carrier,
    (∀ j : ActualRootRepair.Ports, ActualRootRepair.label j ≠ v) →
    CarrierEvents.vector v 0 = 0 ∧ CarrierEvents.vector v 1 = 0 := by decide +kernel

theorem first_wall_ports (record : Bool) :
    localMode 0 false record = if record then ActualRootRepair.pack 0 oddReference
      else ActualRootRepair.pack oddReference 0 := by
  funext v
  by_cases hv : v ∈ Set.range ActualRootRepair.label
  · obtain ⟨j, rfl⟩ := hv
    simp only [localMode, coordinateSeed, Matrix.mulVec_single_one, Matrix.col_apply,
      CarrierParity.embedding, Records.label_vector]
    cases record <;> rcases j with i | i <;> fin_cases i <;>
      simp only [axis, Bool.false_eq_true, ite_false, ite_true, ActualRootRepair.pack,
        ActualRootRepair.encoded_coordinate, Sum.elim_inl, Sum.elim_inr] <;>
      norm_num [oddReference] <;> ring
  · have hn (j : ActualRootRepair.Ports) : ActualRootRepair.label j ≠ v :=
      fun h => hv ⟨j,h⟩
    obtain ⟨h0,h1⟩ := outside_moving_axes v hn
    have hz (a b : Fin 2 → ℂ) : ActualRootRepair.pack a b v = 0 := by
      simp [ActualRootRepair.pack, ActualRootRepair.embedding, mulVec, dotProduct,
        fun j => Ne.symm (hn j)]
    cases record <;> simp [localMode, coordinateSeed, axis,
       Matrix.col_apply, CarrierParity.embedding, h0, h1, hz]

theorem odd_reference_population : CommonResponse.nsq oddReference = 1 := by
  have h : CommonResponse.nsq (localMode 0 false true) = 1 := by
    unfold localMode CommonResponse.nsq
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, CarrierParity.isometry,
      Matrix.one_mulVec]
    simp [coordinateSeed, dotProduct, Pi.single_apply]
  rw [first_wall_ports] at h
  change CommonResponse.nsq (ActualRootRepair.pack 0 oddReference) = 1 at h
  rw [ActualRootRepair.population] at h
  simpa [LinkExpansion.nsq_eq] using h

/-- With the first-wall root loader, a train of supplied odd record seeds
supplies the odd reference at every corresponding open-route visit. -/
theorem odd_seed_train_restores {N : ℕ} (s : OpenHandoff.State (Fin 2 → ℂ))
    (loaded : ∀ j : Fin N, (loadingRoot 0 false).permMatrix ℂ *ᵥ localMode 0 false false =
      ActualRootRepair.pack 0 (s (j.val + 1 : ℤ)).2) :
    (∀ j : Fin N, (OpenHandoff.run s (j.val + 1) 0).1 = oddReference) ∧
      OpenReferenceFlow.incomingPopulation s N = N := by
  have hrest : ∀ j : Fin N, (OpenHandoff.run s (j.val + 1) 0).1 = oddReference := by
    apply (OpenHandoff.acceptance_iff_supply s (· = oddReference) N).mpr
    intro j
    have h := loaded j
    rw [load_record_coordinate, Bool.not_false, first_wall_ports] at h
    change ActualRootRepair.pack 0 oddReference =
      ActualRootRepair.pack 0 (s (j.val + 1 : ℤ)).2 at h
    exact (ActualRootRepair.pack_injective _ _ _ _ h).2.symm
  refine ⟨hrest, ?_⟩
  rw [OpenHandoff.population_required s oddReference N hrest, odd_reference_population, mul_one]

end ParticleSubstrate.OddReferenceSource
