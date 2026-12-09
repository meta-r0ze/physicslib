import PMElementaryParticles.ElectricPrimitiveFlagCosts
import PMAction.WallChiralCurrent

/-! Abstract electric-kick masks and supplied state-flag accounts on spacetime spin times an independent packet. The internal-axis register current/readout is retired. These circuit identities do not select a microscopic implementation or minimum price.
The rest line hamiltonian 0 δ is the aligned-root line at rest
(`PMKAutomaton.RootFermion.root_rest`). -/
noncomputable section
namespace PMElementaryParticles.ElectricChiralKick
open Matrix PMAction ConcreteFermion PMConstants.PacketGaugeActions
open ElectricHeavyRecord ElectricFourPortRecord
open scoped Kronecker Matrix.Norms.Operator
def port : Sites → Fin 4 := Sum.elim id id

def onHigh (j : Fin 4) : Bool := decide (2 ≤ j.val)

def onLow (j : Fin 4) : Bool := decide (j.val % 2 = 1)

def packetQ : Matrix Channels Channels ℂ := diagonal fun c => (q c : ℂ)

theorem packetQ_hermitian : packetQ.IsHermitian := by
  rw [packetQ, Matrix.isHermitian_diagonal_iff]
  intro i
  change star (q i : ℂ) = (q i : ℂ)
  simp

theorem projector_high :
    WallChiralCurrent.projector =
      diagonal (fun i : Sites => if onHigh (port i) then (1 : ℂ) else 0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [WallChiralCurrent.projector, WallChiralCurrent.chirality, onHigh, port,
      ConcreteFermion.gamma, Matrix.one_apply, Matrix.diagonal_apply]

def kickOn (select : Fin 4 → Bool) (t : ℝ) : Matrix (Sites × Channels) (Sites × Channels) ℂ :=
  diagonal (fun i => if select (port i.1) then phase t i.2 else 1)

def swapSite : Equiv.Perm Sites :=
  Equiv.Perm.sumCongr (Equiv.swap (1 : Fin 4) 2) (Equiv.swap 1 2)

private theorem swap_bank_coordinate :
    fromBlocks swapBits 0 0 swapBits = swapSite.permMatrix ℂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [swapBits, swapSite, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.swap_apply_def]

/-- Each bank summand carries the same four-port kick at a fixed
payload, with no transition to the other summand or payload. -/
theorem kick_on_summand (high wall : Bool) (t : ℝ) (a : Channels) (i j : Fin 4) :
    let place : Fin 4 → Sites := if wall then Sum.inr else Sum.inl
    kickOn (if high then onHigh else onLow) t (place i, a) (place j, a) =
      kick high (phase t a) i j := by
  cases high <;> cases wall <;> fin_cases i <;> fin_cases j <;>
    simp [kickOn, onHigh, onLow, port, kick]

/-- The first coordinate is a rest seed on the first carrier wall. -/
theorem clean_first_seed_at_rest :
    ConcreteFermion.hamiltonian 0 0 *ᵥ
        Sum.elim (Pi.single (0 : Fin 4) (1 : ℂ)) (fun _ => 0) = 0 := by
  rw [ConcreteFermion.kernel_coordinates]
  simp

/-- A balanced four-port bank on one summand uses gapped coordinates.
The live rest wire on that wall cannot serve as this prepared bank. -/
theorem balanced_bank_leaves_rest (wall : Bool) :
    ConcreteFermion.hamiltonian 0 0 *ᵥ
      (if wall then Sum.elim (fun _ => 0) (bank 1 1)
        else Sum.elim (bank 1 1) (fun _ => 0)) ≠ 0 := by
  intro h
  have hz := (ConcreteFermion.kernel_coordinates _).mp h
  cases wall
  · have hc := hz.1
    norm_num [bank] at hc
  · have hc := hz.2.2.1
    norm_num [bank] at hc

/-! ### Executing and charging the swapped current on a balanced bank -/

private theorem swap_bank (x y : ℂ) : swapBits *ᵥ bank x y = bank y x := by
  ext i
  fin_cases i <;>
        norm_num [swapBits, bank, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

private theorem high_seed (z : ℂ) : kick true z *ᵥ bank 1 1 = bank 1 z := by
  ext i
  rw [kick, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [bank, div_eq_mul_inv]

private theorem low_seed (z : ℂ) : kick false z *ᵥ bank 1 1 = bank z 1 := by
  ext i
  rw [kick, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [bank, div_eq_mul_inv]

/-- A balanced seed absorbs the incoming swap exactly. The one remaining
swap realizes the low kick, so the short decoder receives its usual input. -/
theorem two_kicks_from_one_current (x y : ℂ) :
    kick true y *ᵥ (swapBits *ᵥ (kick true x *ᵥ bank 1 1)) =
      kick true y *ᵥ (kick false x *ᵥ bank 1 1) := by
  rw [high_seed, swap_bank, low_seed]

theorem bank_swap_flag (x y : ℂ) :
    CommonResponse.stateFlag swapBits (bank x y) = Complex.normSq (x - y) / 8 := by
  rw [CommonResponse.stateFlag, swap_bank]
  have h : bank x y - bank y x = ![0, (x - y) / 2, -(x - y) / 2, 0] := by
    ext i
    fin_cases i <;> simp [bank] <;> ring
  rw [h, LinkExpansion.nsq_eq, Fin.sum_univ_four]
  norm_num [Complex.normSq_div]
  have hn : Complex.normSq (y - x) = Complex.normSq (x - y) := by
    rw [show y - x = -(x - y) by ring, Complex.normSq_neg]
  rw [hn]
  ring

private theorem first_flag (z : ℂ) :
    CommonResponse.stateFlag (kick true z) (bank 1 1) =
      CommonResponse.stateFlag (kick false z) (bank 1 1) := by
  rw [CommonResponse.stateFlag, CommonResponse.stateFlag, high_seed, low_seed]
  have h₁ : bank 1 1 - bank 1 z = ![0, 0, (1 - z) / 2, (1 - z) / 2] := by
    ext i; fin_cases i <;> simp [bank] <;> ring
  have h₂ : bank 1 1 - bank z 1 = ![0, (1 - z) / 2, 0, (1 - z) / 2] := by
    ext i; fin_cases i <;> simp [bank] <;> ring
  rw [h₁, h₂]
  simp [LinkExpansion.nsq_eq, Fin.sum_univ_four]

/-- The extra physical swap between the two current pulses has an exact
state flag. This prices the shared-current realization, in addition to
the earlier direct-mask exposure ledger. -/
def interPulseSwapFlag (label : Channels) : ℝ :=
  DiagonalReadout.flag (3 * Real.pi / 2 * q label) / 2

theorem swapped_exposure_toll (label : Channels) :
    let x := phase (3 * Real.pi / 2) label
    let y := phase (3 * Real.pi) label
    CommonResponse.stateFlag (kick true x) (bank 1 1) +
      CommonResponse.stateFlag swapBits (kick true x *ᵥ bank 1 1) +
      CommonResponse.stateFlag (kick true y) (swapBits *ᵥ (kick true x *ᵥ bank 1 1)) =
        exposureFlagSum label + interPulseSwapFlag label := by
  dsimp only
  rw [first_flag, high_seed, swap_bank, bank_swap_flag]
  have he := exposure_eq_flags label
  rw [low_seed] at he
  rw [← he, interPulseSwapFlag, phase, DiagonalReadout.normSq_one_sub_exp]
  ring

/-- A supplied forward record event using the abstract mask interaction,
its intervening swap, and the short decoder at bit-reversed ports. -/
def chiralForwardFlagCost (label : Channels) : ℝ :=
  ElectricPrimitiveFlagCosts.primitiveForwardFlagCost label + interPulseSwapFlag label

/-- The electric generator supplies identical phase histories to both
packet wall slots. Their equal-superposition flag ledger has that same price. -/
theorem total_toll_wall_pair (label : Channels) :
    chiralForwardFlagCost (ControlledGluedRegister.opposite label) = chiralForwardFlagCost label := by
  simp only [chiralForwardFlagCost, ElectricPrimitiveFlagCosts.primitiveForwardFlagCost, exposureFlagSum, interPulseSwapFlag,
    phase_opposite, (ElectricHeavyRecord.same_wall_pair label).1]

open ProtocolFlagCosts in
theorem total_tolls (a : Fin 3) :
    chiralForwardFlagCost electronStatic = 13 / 4 ∧ chiralForwardFlagCost (downStatic a) = 11 / 4 ∧
      chiralForwardFlagCost (upStatic a) = 5 / 2 ∧ chiralForwardFlagCost neutrinoStatic = 1 := by
  obtain ⟨he, hd, hu, hn⟩ := HeavyFlipControl.static_record_codes a
  obtain ⟨te, td, tu, tn⟩ := ElectricPrimitiveFlagCosts.forward_tolls a
  change HeavyFlipControl.labelRecord electronStatic = (true, true) at he
  change HeavyFlipControl.labelRecord (downStatic a) = (false, true) at hd
  change HeavyFlipControl.labelRecord (upStatic a) = (false, false) at hu
  change HeavyFlipControl.labelRecord neutrinoStatic = (true, false) at hn
  have hs (label : Channels) : interPulseSwapFlag label =
      (1 - (phase (3 * Real.pi / 2) label).re) / 4 := by
    rw [phase, Complex.exp_ofReal_mul_I_re, interPulseSwapFlag, DiagonalReadout.flag]
    ring
  simp only [chiralForwardFlagCost, hs, te, td, tu, tn, phase_codes, address, he, hd, hu, hn,
    Bool.false_eq_true, ite_true, ite_false]
  change (3 : ℝ) + (1 - Complex.I.re) / 4 = 13 / 4 ∧
    5 / 2 + (1 - (-Complex.I).re) / 4 = 11 / 4 ∧
    2 + (1 - (-1 : ℂ).re) / 4 = 5 / 2 ∧
    1 + (1 - (1 : ℂ).re) / 4 = 1
  norm_num

open ProtocolFlagCosts in
/-- The extra swap changes the two gaps to one half and one quarter. -/
theorem total_ladder (a : Fin 3) :
    PersistenceMechanics.EffectiveAction.attenuationWeight 1 (chiralForwardFlagCost electronStatic) <
        PersistenceMechanics.EffectiveAction.attenuationWeight 1 (chiralForwardFlagCost (downStatic a)) ∧
      PersistenceMechanics.EffectiveAction.attenuationWeight 1 (chiralForwardFlagCost (downStatic a)) <
        PersistenceMechanics.EffectiveAction.attenuationWeight 1 (chiralForwardFlagCost (upStatic a)) := by
  obtain ⟨he, hd, hu, -⟩ := total_tolls a
  rw [TollAmplitude.wireAmplitude_lt_iff, TollAmplitude.wireAmplitude_lt_iff, he, hd, hu]
  norm_num

end PMElementaryParticles.ElectricChiralKick
