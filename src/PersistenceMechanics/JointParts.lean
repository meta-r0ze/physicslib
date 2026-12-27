import PersistenceMechanics.Population
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-!
# The parts of a joint state

`M a b` is the joint amplitude of two parts. The state is **plain** if it is a product `u a * v b`, and entangled if not. The first part by itself is read by `first M = M Mᴴ`, and the second by `second M`.

**Five things that are not the same.**

| Word | Here |
| --- | --- |
| Part that can be addressed | An index of `M`. A move of one part multiplies `M` from one side |
| Room for information | `Population.Separate`: each choice of values is there (`Population.room`) |
| Independence of the states | `M` is plain |
| Local record | `first M`. It follows its own rule under local moves (`own_rule`) |
| Part that is held by itself | `Held H M a`: each state of the part that goes with a state of the other one only turns its phase, all at one rate (`held_iff`) |

**`Population.Separate` counts room and not held parts.** `not_separate`: the local records of a joint state are not separate, since one part cannot be pure if the other is not. But each follows its own rule. So a limit on separate readings is no limit on held parts.

**A part can be held without a state of its own.** `dressed_held`: let the columns of `V` be modes of `H` with one rate. Then for each amplitude `c` of the labels both parts of `V c Wᵀ` are held. `dressed_plain`: and it is entangled exactly if `c` is.

**What can one part do for the other?**
* `cannot_help`: a move of the second part does not change what the first is by itself. So if a disturbance changed this, only the first part can take it back.
* `either_end`: in the fully entangled state it changes nothing there, and then either part can take it back.

**The bill.** `bill_adds`: with a local update the rates add, for each state, entangled or not. **So entanglement alone saves nothing.** A saving needs a term in the update that acts on both.
`rate_kept`: an update that commutes with the whole generator keeps the rate. So one part of the rate `a` never becomes two of the rate `a` by itself, if `a` is not zero.

No substrate is assumed here.
-/

namespace PersistenceMechanics.JointParts
open Matrix Population ReversibleEncoding
variable {A B L K : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype K]

/-- A product of a state of each part. -/
def Plain {A B : Type*} (M : Matrix A B ℂ) : Prop := ∃ (u : A → ℂ) (v : B → ℂ), M = vecMulVec u v

/-- What the first part is by itself. -/
def first (M : Matrix A B ℂ) : Matrix A A ℂ := M * Mᴴ

/-- What the second part is by itself. -/
def second (M : Matrix A B ℂ) : Matrix B B ℂ := Mᴴ * M

/-- **The local record follows its own rule**, whatever is done to the other part. -/
theorem own_rule [DecidableEq B] (P : Matrix A A ℂ) {Q : Matrix B B ℂ} (hQ : Q * Qᴴ = 1) (M : Matrix A B ℂ) : first (P * M * Q) = P * first M * Pᴴ := by
  simp only [first, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

/-- **A part cannot take back what was done to the other one**, if this changed what the other one is by itself. -/
theorem cannot_help [DecidableEq B] {P : Matrix A A ℂ} {M : Matrix A B ℂ} (h : first (P * M) ≠ first M) {Q : Matrix B B ℂ} (hQ : Q * Qᴴ = 1) : P * M * Q ≠ M := fun e => h <| by
  have a := own_rule P hQ M
  rw [e] at a
  rw [a]; simp only [first, conjTranspose_mul, Matrix.mul_assoc]

/-- **In the fully entangled state either part can take it back.** Its local record did not change. -/
theorem either_end [DecidableEq A] (z : ℂ) {P : Matrix A A ℂ} (hP : P * Pᴴ = 1) : P * (z • (1 : Matrix A A ℂ)) * Pᴴ = z • 1 ∧ first (P * (z • (1 : Matrix A A ℂ))) = first (z • (1 : Matrix A A ℂ)) := by
  have e : P * (z • (1 : Matrix A A ℂ)) * Pᴴ = z • 1 := by simp [hP]
  refine ⟨e, ?_⟩
  simp [first, hP]

/-- **The two local records are not separate readings** (`Population.Separate`). `p` and `q` have the weight one, and no state has the first record of `p` and the second record of `q`: one part cannot be pure if the other one is not. -/
theorem not_separate : ∃ p q : Matrix (Fin 2) (Fin 2) ℂ, (first p).trace = 1 ∧ (first q).trace = 1 ∧ ¬∃ M : Matrix (Fin 2) (Fin 2) ℂ, first M = first p ∧ second M = second q := by
  let z : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have zz : z * star z = 1 / 2 := by
    simp only [z, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have fp : first (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![1, 0] := by
    rw [first, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  refine ⟨diagonal ![1, 0], z • 1, by rw [fp]; simp [trace_diagonal], ?_, ?_⟩
  · simp only [first, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, zz, trace_smul, trace_one, Fintype.card_fin]; norm_num
  · rintro ⟨M, e1, e2⟩
    have d1 := congrArg det e1
    have d2 := congrArg det e2
    rw [fp, first, det_mul, det_diagonal] at d1
    have q2 : second (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℂ) • 1 := by
      simp only [second, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, mul_comm (star z), zz]
    rw [q2, second, det_mul, mul_comm, d1, det_smul, det_one] at d2
    norm_num at d2

/-! ## Parts that are held -/

/-- The first part is held: the update `H` of this part gives the whole one rate. -/
def Held (H : Matrix A A ℂ) (M : Matrix A B ℂ) (a : ℂ) : Prop := H * M = a • M

/-- **So each state of the part that goes with a state of the other one is a mode of the part's own update.** The part itself need not have one state. -/
theorem held_iff (H : Matrix A A ℂ) (M : Matrix A B ℂ) (a : ℂ) : Held H M a ↔ ∀ φ : B → ℂ, H *ᵥ (M *ᵥ φ) = a • (M *ᵥ φ) := by
  classical
  constructor
  · intro h φ; rw [mulVec_mulVec, h, smul_mulVec]
  · intro h
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    rw [mulVec_mulVec, ← smul_mulVec] at this
    simpa using this

omit [Fintype B] in
/-- **Labels that the update does not read may be entangled in each way.** -/
theorem dressed_held {H : Matrix A A ℂ} {V : Matrix A L ℂ} {a : ℂ} (h : H * V = a • V) (c : Matrix L K ℂ) (W : Matrix B K ℂ) : Held H (V * c * Wᵀ) a := by
  rw [Held, Matrix.mul_assoc V, ← Matrix.mul_assoc H, h, smul_mul]

/-- **The whole is entangled exactly if the labels are.** -/
theorem dressed_plain [DecidableEq L] [DecidableEq K] {V : Matrix A L ℂ} {W : Matrix B K ℂ} {V' : Matrix L A ℂ} {W' : Matrix K B ℂ} (hV : V' * V = 1) (hW : W' * W = 1) (c : Matrix L K ℂ) : Plain (V * c * Wᵀ) ↔ Plain c := by
  constructor
  · rintro ⟨u, v, e⟩
    refine ⟨V' *ᵥ u, W' *ᵥ v, ?_⟩
    have hT : Wᵀ * W'ᵀ = 1 := by rw [← transpose_mul, hW, transpose_one]
    have : c = V' * (V * c * Wᵀ) * W'ᵀ := by
      rw [Matrix.mul_assoc V, ← Matrix.mul_assoc V', hV, Matrix.one_mul, Matrix.mul_assoc, hT, Matrix.mul_one]
    rw [this, e, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  · rintro ⟨u, v, rfl⟩
    exact ⟨V *ᵥ u, W *ᵥ v, by rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]⟩

/-- **The rates add, for each state.** The update is `H` on the first part and `G` on the second, with no common term. -/
theorem bill_adds {H : Matrix A A ℂ} {G : Matrix B B ℂ} {M : Matrix A B ℂ} {a b : ℂ} (h : Held H M a) (g : Held G Mᵀ b) : H * M + M * Gᵀ = (a + b) • M := by
  have : M * Gᵀ = b • M := by simpa [transpose_mul] using congrArg transpose g
  rw [h, this, add_smul]

/-- **The rate of the whole is kept.** `U` is any update that commutes with the generator `H` of the whole. If the state has the rate `a` before and the rate `b` after, they are equal. -/
theorem rate_kept [DecidableEq A] {H U : Matrix A A ℂ} (comm : H * U = U * H) {ψ : A → ℂ} {a b : ℂ} (before : H *ᵥ ψ = a • ψ) (after : H *ᵥ (U *ᵥ ψ) = b • (U *ᵥ ψ)) (ne : U *ᵥ ψ ≠ 0) : a = b := by
  rw [mulVec_mulVec, comm, ← mulVec_mulVec, before, mulVec_smul] at after
  have : (a - b) • (U *ᵥ ψ) = 0 := by rw [sub_smul, after, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right ne)

end PersistenceMechanics.JointParts
