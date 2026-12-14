import ParticleAction.Flavor.Theta23Wall
import ParticleFlavor.NativeMassBasis
import ParticleAction.PassageAction
import ParticleConstants.MassInterfaceTransmission

/-! A local incoming mass column passes through N before the charged
raising vertex. U is the output frame and D the input frame. For the
reverse channel take the adjoint of the complete map. The detector reads
a projector overlap, never a controller for N. -/
noncomputable section
namespace ParticleFlavor.CurrentProbe
open Matrix ParticleAction DensityGrain FlavorCurrent
open ParticleConstants.MassInterface PersistenceMechanics.ImpedanceMatching

/-- The chiral lift uses exactly the existing interaction-basis current.
N acts on the incoming generation register only. -/
theorem charged (U N D : M) :
    (E8Action.FlavorWallReduction.basis (basis U (N*D)))ᴴ *
      NativeFlavorCurrent.modelCurrent raising *
      E8Action.FlavorWallReduction.basis (basis U (N*D)) =
    NativeFlavorCurrent.modelCurrent (fromBlocks 0 (mixing U (N*D)) 0 0) :=
  NativeFlavorCurrent.charged_matrix U (N*D)

theorem normalized (U N D : M) (hu : U ∈ unitary _) (hn : N ∈ unitary _)
    (hd : D ∈ unitary _) : mixing U (N*D) ∈ unitary M :=
  mixing_unitary U (N*D) hu.2 (show N*D ∈ unitary M from mul_mem hn hd).2

/-- Both projectors are expressed in the same local interaction frame.
No column phase occurs in the resulting branch probability. -/
theorem projected (U N D : M) (i j : Fin 3) :
    (columnRays U i * conjugateStep N (columnRays D j)).trace.re =
      NodeRecord.branchWeight (mixing U (N*D)) i j := by
  have e : columnRays U i = U * columnRays (1 : M) i * Uᴴ := by
    simpa [conjugateStep] using column_update U (1 : M) i
  rw [e, ← column_update, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm U, Matrix.mul_assoc]
  have h : Uᴴ * columnRays (N*D) j * U = columnRays (mixing U (N*D)) j := by
    simp only [mixing, column_update Uᴴ, conjugateStep, conjTranspose_conjTranspose]
  rw [h]
  have diag (X : M) : (columnRays (1 : M) i * X).trace = X i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, columnRays, density,
      Matrix.one_apply, Matrix.col, Matrix.vecMulVec_apply]
  rw [diag]
  exact born_from_columns _ _ _

/-- The complete positive-flux ledger. The price of reflection is paid
only once, independently of how the transmitted power is distributed. -/
theorem flux (U N D : M) (hu : U ∈ unitary _) (hn : N ∈ unitary _) (hd : D ∈ unitary _)
    (j : Fin 3) {P B s l : ℝ} (hp : 0 < P) (hs : 0 < s) (hl : 0 < l)
    (fit : Admissible P B s l) :
    Real.sqrt (1-B/P) ≤ amplitude s l ∧
    P * reflection s l ^ 2 + (∑ i, P * amplitude s l ^ 2 *
      (columnRays U i * conjugateStep N (columnRays D j)).trace.re) = P := by
  refine ⟨(admissible_coupling hp hs hl (show CouplingReadout (amplitude s l) s l from rfl)).mp fit, ?_⟩
  simp_rw [projected]
  rw [← Finset.mul_sum, NodeLaws.born_columns _ (normalized U N D hu hn hd).1,
    mul_one, amplitude_sq hs hl, ledger]

/-- Even fixing the physical node N and output frame U leaves every
unitary current possible if the input link is specified only by its
spectrum. The witness diagonalizes the constructed link at those masses. -/
theorem freedom (U N W : M) (hu : U ∈ unitary _) (hn : N ∈ unitary _)
    (hw : W ∈ unitary _) (m : Fin 3 → ℝ) :
    ∃ D : M, D ∈ unitary M ∧ mixing U (N*D) = W ∧
      E8Action.FlavorEvolution.hamiltonian D m * D = D * E8Action.LinkExpansion.genDiag m := by
  have hn' : Nᴴ ∈ unitary M := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Nᴴ)ᴴ * Nᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact hn.2
  have hd : Nᴴ * (U * W) ∈ unitary M := mul_mem hn' (mul_mem hu hw)
  refine ⟨_, hd, ?_, MassMixing.diagonalizes _ m hd.2⟩
  have a : N * Nᴴ = 1 := hn.2
  have b : Uᴴ * U = 1 := hu.1
  rw [mixing, ← Matrix.mul_assoc N, a, one_mul, ← Matrix.mul_assoc, b, one_mul]

/-- Splitting a passage at an intermediate mass frame leaves the complete
current unchanged. A fixed class for each factor is extra information. -/
theorem splice (U K D A B : M) (hk : K ∈ unitary _) :
    mixing U (B*K) * mixing K (A*D) = mixing U ((B*A)*D) := by
  have h : K*Kᴴ = 1 := hk.2
  simp only [mixing, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc K, h, one_mul]

/-- A positive incident flux can be distributed unevenly between outputs,
but its common transmission cannot cause the asymmetry. -/
theorem overlap (U N D : M) (i k j : Fin 3) {P s l : ℝ}
    (hp : 0 < P) (hs : 0 < s) (hl : 0 < l) :
    let w := P * amplitude s l ^ 2
    let R := conjugateStep N (columnRays D j)
    Flavor.Theta23Wall.asym (w * (columnRays U i * R).trace.re)
      (w * (columnRays U k * R).trace.re) =
    Flavor.Theta23Wall.asym (NodeRecord.branchWeight (mixing U (N*D)) i j)
      (NodeRecord.branchWeight (mixing U (N*D)) k j) := by
  have h := (amplitude_bounds hs hl).1
  dsimp only
  rw [projected, projected, Flavor.Theta23Wall.common_wall_cancels _ _ _ (by positivity)]

/-- Positive flux and a fixed reserve still allow a family of transmission
strengths whenever the reserve permits nonzero reflection. -/
theorem outlet_range (P B r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)
    (fit : P * r^2 ≤ B) :
    Admissible P B (1-r) (1+r) ∧ amplitude (1-r) (1+r)^2 = 1-r^2 := by
  constructor
  · simpa only [Admissible, reflected, realize] using fit
  · rw [amplitude_sq (by linarith) (by linarith), transmission, realize]
end ParticleFlavor.CurrentProbe
