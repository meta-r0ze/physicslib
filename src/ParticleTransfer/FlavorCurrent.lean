import E8Action.ChargedCurrent
import ParticleTransfer.CKMClosure

/-! Generation mixing in the generation-universal weak current.
The complete mass bases and three-generation state space are inputs; this does
not select the mass links, mixing angles or physical generation count. The
doublet generators themselves are Paper II's (`upstream_raising`,
`neutral_doublet_generator`), not free parameters. -/
noncomputable section
namespace ParticleTransfer.FlavorCurrent
open Matrix
abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def basis (Uu Ud : M) := fromBlocks Uu 0 0 Ud
def raising : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := fromBlocks 0 1 0 0
def lowering : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := fromBlocks 0 0 1 0

def doubletLift (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fromBlocks (T 0 0 • (1 : M)) (T 0 1 • (1 : M))
    (T 1 0 • (1 : M)) (T 1 1 • (1 : M))

theorem upstream_raising : doubletLift E8Action.ChargedCurrent.Tp = raising := by
  rw [E8Action.ChargedCurrent.raising_entries.1]
  simp [doubletLift,raising]

/-- **The weak-isospin generator is Paper II's doublet `T₃`.** The up-type
eigenvalue is `+1/2`, the down-type `−1/2`; these are weak isospin, not electric charge or a new
flavor input. (The charged generator is `T₊`, `upstream_raising`.) -/
theorem neutral_doublet_generator :
    doubletLift E8Action.ChargedCurrent.T3 =
      fromBlocks ((1 / 2 : ℂ) • (1 : M)) 0 0 ((-1 / 2 : ℂ) • (1 : M)) := by
  unfold doubletLift E8Action.ChargedCurrent.T3
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [fromBlocks, Matrix.smul_apply]

def mixing (Uu Ud : M) := Uuᴴ * Ud

/-- Generation-universal raising in the interaction basis becomes the mixing
matrix in the mass basis. The conjugate vertex contains its adjoint. -/
theorem charged_in_mass_basis (Uu Ud : M) :
    (basis Uu Ud)ᴴ * raising * basis Uu Ud = fromBlocks 0 (mixing Uu Ud) 0 0 := by
  simp [basis, raising, mixing, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem lowering_in_mass_basis (Uu Ud : M) :
    (basis Uu Ud)ᴴ * lowering * basis Uu Ud = fromBlocks 0 0 (mixing Uu Ud)ᴴ 0 := by
  simp [basis, lowering, mixing, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_mul]

theorem mixing_unitary (Uu Ud : M) (hu : Uu*Uuᴴ=1) (hd : Ud*Udᴴ=1) :
    mixing Uu Ud ∈ unitary M := by
  have h := CKMClosure.basis_change_unitary Uu Ud hu hd
  exact ⟨mul_eq_one_comm.mp h, h⟩

/-- A universal scalar coefficient commutes with generation basis changes;
this is a conditional neutral-current flavor-diagonality statement. -/
theorem neutral_in_mass_basis (Uu Ud : M) (hu : Uu*Uuᴴ=1) (hd : Ud*Udᴴ=1)
    (cu cd : ℂ) :
    (basis Uu Ud)ᴴ * fromBlocks (cu • (1 : M)) 0 0 (cd • (1 : M)) * basis Uu Ud =
      fromBlocks (cu • (1 : M)) 0 0 (cd • (1 : M)) := by
  have hu' : Uuᴴ*Uu=1 := mul_eq_one_comm.mp hu
  have hd' : Udᴴ*Ud=1 := mul_eq_one_comm.mp hd
  simp [basis, fromBlocks_conjTranspose, fromBlocks_multiply, hu', hd']

/-- The previously derived chiral charged-vertex factor is retained when
changing generation bases; the change supplies mixing, not a new coupling. -/
theorem charged_coefficient (Uu Ud : M) (g : ℂ) :
    (basis Uu Ud)ᴴ * ((g/(2*Real.sqrt 2)) • raising) * basis Uu Ud =
      (g/(2*Real.sqrt 2)) • fromBlocks 0 (mixing Uu Ud) 0 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, charged_in_mass_basis]

/-- **Reading the vertex from the other member reverses the Jarlskog sign.** -/
theorem jarlskog_adjoint (V : M) : CKM.jarlskog Vᴴ = - CKM.jarlskog V := by
  unfold CKM.jarlskog
  have h : Vᴴ 0 0 * Vᴴ 1 1 * (starRingEnd ℂ) (Vᴴ 0 1) * (starRingEnd ℂ) (Vᴴ 1 0) =
      (starRingEnd ℂ) (V 0 0 * V 1 1 * (starRingEnd ℂ) (V 0 1) * (starRingEnd ℂ) (V 1 0)) := by
    simp only [conjTranspose_apply, RCLike.star_def, map_mul, Complex.conj_conj] <;> ring
  rw [h, Complex.conj_im]

/-- **The printed PMNS matrix is the lepton vertex read downward.** The charged generator is
Paper II's `T₊` (`upstream_raising`), and the raising vertex in the mass basis is
`mixing Uupper Ulower` (`charged_in_mass_basis`). In the lepton doublet the upper member
(`T₃ = +1/2`) is the neutrino: its hop roots are the up quark's, and the electron's are their
negatives (ParticleConstants `MassHop.isospin_links_antipodal`). So the lepton vertex is
`mixing Uν Ue`. The PMNS readout `Ueᴴ Uν` puts the charged leptons, the lower member, on the rows:
it is the adjoint, and its Jarlskog sign is reversed. The CKM readout `Uuᴴ Ud` is the vertex
itself. So one oriented vertex phase in both sectors reads with opposite signs in the CKM and
PMNS conventions. The overall sign remains the wall-naming convention (`CKM`, `LinkFlux.flux_swapped`);
this fixes the relative sign. -/
theorem lepton_readout_reverses (Uν Ue : M) :
    Ueᴴ * Uν = (mixing Uν Ue)ᴴ ∧ CKM.jarlskog (Ueᴴ * Uν) = - CKM.jarlskog (mixing Uν Ue) := by
  have h : Ueᴴ * Uν = (mixing Uν Ue)ᴴ := by
    simp [mixing, conjTranspose_mul]
  exact ⟨h, by rw [h, jarlskog_adjoint]⟩

end ParticleTransfer.FlavorCurrent
