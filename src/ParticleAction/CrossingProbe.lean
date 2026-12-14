import ParticleAction.Flavor.Theta23Wall
import ParticleAction.PassageAction

/-! Independent reference comparisons of a local three-class gate.
The second setting rotates the comparison arm only. It is not a second
physical passage or a claim that the apparatus admits a phase standard. -/
noncomputable section
namespace ParticleAction.CrossingProbe
open Matrix E8Action.CommonResponse NodeCarrier NodeLaws

theorem quarter_unitary (U : Register) (h : U ∈ unitary _) :
    (-Complex.I) • U ∈ unitary _ := by
  have hu : Uᴴ * U = 1 := h.1
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change ((-Complex.I) • U)ᴴ * ((-Complex.I) • U) = 1
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul]
  simp

/-- Recover the diagonal as a complex amplitude relative to the same
phase standard at preparation and analysis. -/
theorem diagonal (U : Register) (h : U ∈ unitary _) (j : Fin 3) :
    (U j j).re = 1 - 2 * stateFlag U (Pi.single j 1) ∧
    (U j j).im = 1 - 2 * stateFlag ((-Complex.I) • U) (Pi.single j 1) := by
  rw [PassageAction.basis_flag U h, PassageAction.basis_flag _ (quarter_unitary U h)]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- Fraction leaving the input class, evaluated solely from two flags. -/
def transfer (U : Register) (j : Fin 3) : ℝ :=
  let f := stateFlag U (Pi.single j 1)
  let g := stateFlag ((-Complex.I) • U) (Pi.single j 1)
  4*f*(1-f) - (1-2*g)^2

theorem transfer_eq (U : Register) (h : U ∈ unitary _) (j : Fin 3) :
    transfer U j = 1 - NodeRecord.branchWeight U j j := by
  have e := PassageAction.escape U h j
  have s := born_columns U h.1 j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at s
  unfold transfer
  dsimp only at e ⊢
  rw [← (diagonal U h j).2]
  linarith

/-- First crossing fixes index 1. The diagonal response on 0 gives the
0 ← 2 probability even with a complex diagonal. -/
theorem first (A : Register) (ha : OneClassNode A 1) :
    NodeRecord.branchWeight A 0 2 = transfer A 0 := by
  have e := born_rows A ha.1.2 0
  have z : NodeRecord.branchWeight A 0 1 = 0 := by
    simpa using born_reference_column A 1 ha.2 0
  rw [Fin.sum_univ_three, z] at e
  rw [transfer_eq A ha.1]
  linarith

/-- The second independent probe fixes index 0. -/
theorem second (B : Register) (hb : OneClassNode B 0) :
    NodeRecord.branchWeight B 1 2 = transfer B 1 := by
  have e := born_rows B hb.1.2 1
  have z : NodeRecord.branchWeight B 1 0 = 0 := by
    simpa using born_reference_column B 0 hb.2 1
  rw [Fin.sum_univ_three, z] at e
  rw [transfer_eq B hb.1]
  linarith

/-- Chronological A then B. The identities need only the indicated fixed
axes in one common frame. There is no reset between these gates. -/
theorem pair (A B : Register) (ha : OneClassNode A 1) (hb : OneClassNode B 0) :
    NodeRecord.branchWeight (B*A) 0 2 = transfer A 0 ∧
    NodeRecord.branchWeight (B*A) 1 2 = (1-transfer A 0)*transfer B 1 := by
  have ar := (one_class_node A 1 ha).2.1
  have br := (one_class_node B 0 hb).2.1
  have bc := (one_class_node B 0 hb).1
  have h02 : (B*A) 0 2 = A 0 2 := by
    simp [Matrix.mul_apply, br]
  have h12 : (B*A) 1 2 = B 1 2 * A 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, bc, ar]
  have e := born_columns A ha.1.1 2
  have z : NodeRecord.branchWeight A 1 2 = 0 := by simp [NodeRecord.branchWeight, ar]
  rw [Fin.sum_univ_three, z, first A ha] at e
  have d : NodeRecord.branchWeight A 2 2 = 1-transfer A 0 := by linarith
  constructor
  · rw [← first A ha]
    exact congrArg Complex.normSq h02
  · rw [← d, ← second B hb]
    unfold NodeRecord.branchWeight
    rw [h12, map_mul, mul_comm]

/-- For the conditional chronological order C,A,B, an initial in-cycle
passage C fixes the probed column. No order is selected here. -/
theorem third_column (C A B : Register) (hc : OneClassNode C 2)
    (ha : OneClassNode A 1) (hb : OneClassNode B 0) :
    let W := B*A*C
    NodeRecord.branchWeight W 0 2 = transfer A 0 ∧
    NodeRecord.branchWeight W 1 2 = (1-transfer A 0)*transfer B 1 ∧
    NodeRecord.branchWeight W 2 2 = (1-transfer A 0)*(1-transfer B 1) := by
  have same (i : Fin 3) : NodeRecord.branchWeight (B*A*C) i 2 =
      NodeRecord.branchWeight (B*A) i 2 := by
    unfold NodeRecord.branchWeight
    rw [Matrix.mul_apply]
    simp [(one_class_node C 2 hc).1]
  obtain ⟨e,f⟩ := pair A B ha hb
  have h : B*A ∈ unitary Register := mul_mem hb.1 ha.1
  have g := born_columns (B*A) h.1 2
  rw [Fin.sum_univ_three, e, f] at g
  dsimp only
  rw [same, same, same, e, f]
  exact ⟨rfl, rfl, by linarith⟩

/-- A shared nonzero flux and a nonempty surviving pair leave only
the second transfer in the normalized two-output asymmetry. -/
theorem pair_asymmetry (C A B : Register) (hc : OneClassNode C 2)
    (ha : OneClassNode A 1) (hb : OneClassNode B 0)
    (w : ℝ) (hw : w ≠ 0) (survive : 1-transfer A 0 ≠ 0) :
    Flavor.Theta23Wall.asym (w * NodeRecord.branchWeight (B*A*C) 1 2)
      (w * NodeRecord.branchWeight (B*A*C) 2 2) = 2*transfer B 1-1 := by
  obtain ⟨_,hm,ht⟩ := third_column C A B hc ha hb
  rw [Flavor.Theta23Wall.common_wall_cancels _ _ _ hw, hm, ht,
    Flavor.Theta23Wall.common_wall_cancels _ _ _ survive]
  unfold Flavor.Theta23Wall.asym
  rw [show transfer B 1 + (1 - transfer B 1) = 1 by ring, div_one]
  ring

end ParticleAction.CrossingProbe
