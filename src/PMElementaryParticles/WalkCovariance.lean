import PMElementaryParticles.TrialityWalk
import PMKAutomaton.ClockSymmetryGenerators
import PMAction.AlignedWalk

/-!
# A native carrier obstruction to the full clock-group Clifford assignment

An existing internal D4 root reflects epsilon coordinates 1 and 2. It fixes
the clock and every spacetime root. Its action on all three native carrier
classes is the existing coordinate permutation. That permutation does not
commute with the native beta word, including after odd-coordinate readout.

Therefore assigning the existing Clifford links to spacetime roots cannot
be covariant under the full Gplus action on those native coordinates.
Covariance at a pointwise-fixed root would force both directed links, and
hence their sum beta, to commute. This is a counterexample to that direct
assembly, not to every spin representation or every root walk. A different
spin lift or a smaller retained-data symmetry must be constructed and
justified; neither is supplied as a new physical premise here.
-/
noncomputable section
namespace PMElementaryParticles.WalkCovariance
open Matrix PMAction
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSymmetry
open PMElementaryParticles.ChannelPlacement

def internalSwapRoot : V := sector1Embed (d4FromEps ![0,1,-1,0])

theorem internal_swap_norm : PMSubstrate.Lattices.pairing internalSwapRoot internalSwapRoot=2 := by
  decide +kernel

def internalSwapWeyl : Weyl := liftRoot ⟨internalSwapRoot,internal_swap_norm⟩

theorem internal_swap_checks :
    (∀ j, internalSwapWeyl.val (sectorProjection (basis j))=
      sectorProjection (internalSwapWeyl.val (basis j))) ∧
    internalSwapWeyl.val PMSubstrate.ClockPlane.cu=PMSubstrate.ClockPlane.cu := by decide +kernel

def internalSwap : Gplus :=
  ⟨internalSwapWeyl,commutes_of_basis _ internal_swap_checks.1,Or.inl internal_swap_checks.2⟩

theorem fixes_spacetime_roots : ∀ r ∈ spacetimeRoots, internalSwap.val.val r=r := by
  decide +kernel

def coordinateSwap : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The actual geometric action, checked on every native carrier, not a new label action. -/
theorem native_carrier_action : ∀ c (v : CarrierEvents.Carrier c),
    internalSwap.val.val (sector1Embed (d4FromEps (CarrierEvents.vector v)))=
      sector1Embed (d4FromEps (CarrierEvents.vector (CarrierEvents.permute c coordinateSwap v))) := by
  decide +kernel

theorem embedded_carriers_injective : ∀ c,
    Function.Injective (fun v : CarrierEvents.Carrier c => sector1Embed (d4FromEps (CarrierEvents.vector v))) := by
  decide +kernel

/-- The native permutation also preserves the odd readout, with this coordinate action. -/
theorem odd_action (c : Fin 3) :
    (CarrierEvents.permute c coordinateSwap).permMatrix ℂ*CarrierParity.embedding c=
      CarrierParity.embedding c*(coordinateSwap.permMatrix ℂ) := by
  ext v i
  change ((CarrierEvents.permute c coordinateSwap).permMatrix ℂ*ᵥ
    (fun w => CarrierParity.embedding c w i)) v = _
  rw [Matrix.permMatrix_mulVec]
  simp only [CarrierParity.embedding, CarrierEvents.permute, CarrierEvents.vector,
    CarrierEvents.relabel, PMSubstrate.Channels.boxVec, Function.comp_apply,
    Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  fin_cases i <;> simp [coordinateSwap, Equiv.swap_apply_def, Fin.sum_univ_four]

def coordinateAction : ConcreteFermion.Spin := coordinateSwap.permMatrix ℂ

theorem beta_commutator :
    (coordinateAction*ConcreteFermion.beta-ConcreteFermion.beta*coordinateAction) 0 2=1 := by
  norm_num [coordinateAction, coordinateSwap, ConcreteFermion.beta, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_four, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_def]

theorem coordinate_hermitian : coordinateAction.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateAction,coordinateSwap,conjTranspose_apply,
      Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.swap_apply_def]

theorem clifford_sum (j : Fin 3) :
    LocalUnitary.coefficient j+(LocalUnitary.coefficient j)ᴴ=ConcreteFermion.beta := by
  simp only [LocalUnitary.coefficient,conjTranspose_add,conjTranspose_smul,
    ConcreteFermion.beta_hermitian.eq,(ConcreteFermion.alpha_hermitian j).eq]
  ext a b
  simp [RCLike.star_def]
  ring

/-- No native Clifford direction can meet the fixed-root commutator. -/
theorem no_fixed_root_clifford (j : Fin 3) :
    coordinateAction*LocalUnitary.coefficient j ≠ LocalUnitary.coefficient j*coordinateAction := by
  intro h
  have ha := congrArg conjTranspose h
  have hadj : coordinateAction*(LocalUnitary.coefficient j)ᴴ=
      (LocalUnitary.coefficient j)ᴴ*coordinateAction := by
    simpa only [conjTranspose_mul,coordinate_hermitian.eq] using ha.symm
  have hb : coordinateAction*ConcreteFermion.beta=ConcreteFermion.beta*coordinateAction := by
    rw [← clifford_sum j,mul_add,add_mul,h,hadj]
  have he := beta_commutator
  rw [hb,sub_self] at he
  norm_num at he

end PMElementaryParticles.WalkCovariance
