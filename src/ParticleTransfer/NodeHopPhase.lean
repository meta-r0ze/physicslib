import PersistenceMechanics.InformationTransfer
import ParticleTransfer.LinkFlux
import E8Transfer.WallHopPhase
import E8Action.ConfinedCarrier
import ParticleSubstrate.AlignedSpinLift
import ParticleAction.ChannelPlacement
import E8Constants.ExchangeAxis

/-!
# Testing a temporal phase for a node hop

`ExchangeAxis.spinor_touch` is a statement about epsilon coordinate zero of
an internal/reference carrier. It is not the spacetime coordinate zero in
`AlignedSpinLift.clifford`. In the existing internal embedding all four
spacetime chart coordinates vanish (`internal_spacetime_zero`). This does
not assert zero `E8Action.ClockRing.clockReading` on arbitrary lattice vectors:
`ClockAxis.clock_is_coordinate_zero` is restricted to the aligned root walk.
A map from a generation-changing carrier to a spacetime motion is still needed.

There are three different operators to keep separate. The spatial Wilson
hop is `WallHopPhase.hop`; its chiral quarter turn is already proved there.
The extra-direction wall hop is `DomainWallSpectrum.hop beta gamma`, not a
time shift. It is nilpotent and has no nonzero eigenvalue; its same-chirality
sandwich is zero. The spacetime clock-axis Clifford matrix is beta (up to
chart scale), and its same-chirality sandwich is also zero. Neither zero
matrix has a carrier phase to read.

A complete time update is unitary, for example `ConfinedCarrier.axisStep`
on beta. Its beta eigenvectors have eigenvalues a+b and a-b; for the walk
these are cos(tau) ± i sin(tau). The duration tau is supplied. Projecting
that update to one chirality leaves a real cosine, not a unit-modulus phase
except at special times. A non-unitary directed hopping coefficient is not
the unitary evolution, nor is a Clifford vector itself that evolution.

`WallRestPhase` instead gives all 86 stream eigenmodes, including zero; no
mode-to-node-event map is supplied. The internal spinor label does not select
a spacetime spin eigenvector or a Berry path (`WalkSpinTransport`). These
operator tests therefore identify no parameter-free node-leg phase.
-/
noncomputable section
namespace ParticleTransfer.NodeHopPhase
open Matrix ComplexConjugate E8Action E8Action.ConcreteFermion
open ParticleSubstrate.ClockSymmetry E8Action.AlignedSectors
open ParticleAction.ChannelPlacement

/-- The internal embedding has no spacetime Clifford component. -/
theorem internal_spacetime_zero (w : Fin 4 → ℤ) (i : Fin 4) :
    chart (sector1Embed w) ⟨i.val,by omega⟩ = 0 := by
  rw [sector1Embed, alignedSectorBasis_eq]
  fin_cases i <;>
    simp [chart, liftSector1,
      E8Substrate.Channels.sectorBasis, chartMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- A clock-axis Clifford vector is beta, not an in-wall alpha hop. -/
theorem clock_clifford_chiral :
    (1+gamma) * ParticleSubstrate.AlignedSpinLift.clifford
      (ParticleSubstrate.ClockSymmetry.axis 0) * (1+gamma) = 0 := by
  rw [ParticleSubstrate.AlignedSpinLift.clifford_axis]
  change (1+gamma) * ((4 : ℂ) • beta) * (1+gamma) = 0
  rw [Matrix.mul_smul, Matrix.smul_mul, E8Transfer.WallHopPhase.sandwich_beta, smul_zero]

/-- The extra-direction directed hop leaves a fixed chirality. -/
theorem wall_hop_chiral :
    (1+gamma) * DomainWallSpectrum.hop beta gamma * (1+gamma) = 0 := by
  simp only [DomainWallSpectrum.hop, DomainWallSpectrum.plus,
    mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, E8Transfer.WallHopPhase.sandwich_beta]
  simp

/-- Nilpotence forbids a nonzero hop eigenvalue. This is not a unitary spectrum. -/
theorem wall_hop_eigenvalue (v : Fin 4 → ℂ) (hv : v ≠ 0) (z : ℂ)
    (he : DomainWallSpectrum.hop beta gamma *ᵥ v = z • v) : z = 0 := by
  have hh := WallRest.hop_pair_admissible.1
  have h := congrArg (fun A : Spin => A *ᵥ v) hh
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul] at h
  simp only [Matrix.zero_mulVec] at h
  have hz : z*z = 0 := (smul_eq_zero.mp h).resolve_right hv
  exact (mul_self_eq_zero.mp hz)

/-- The complete beta step has both eigenvalues, with no selected duration. -/
theorem beta_step_eigenvector (v : Fin 4 → ℂ) (e a b : ℂ)
    (he : beta *ᵥ v = e • v) :
    ConfinedCarrier.axisStep beta a b *ᵥ v = (a + b*e) • v := by
  simp [ConfinedCarrier.axisStep, beta_square, Matrix.add_mulVec, he,
    Matrix.smul_mulVec, smul_smul, add_smul]

/-- Projecting the full step is a real cosine for the walk, not a new phase. -/
theorem beta_step_chiral (a b : ℂ) :
    (1+gamma) * ConfinedCarrier.axisStep beta a b * (1+gamma) =
      a • ((1+gamma)*(1+gamma)) := by
  simp only [ConfinedCarrier.axisStep, beta_square, sub_self, add_zero]
  let P : Spin := 1+gamma
  change P * (a • 1 + b • beta) * P = a • (P*P)
  rw [mul_add P (a • 1) (b • beta), add_mul (P*(a • 1)) (P*(b • beta)) P]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [show P*beta*P = 0 from E8Transfer.WallHopPhase.sandwich_beta, smul_zero, add_zero]


/-! ## Four node legs, not six uniform wall-side legs
LinkFlux.flux_cyclic applies a wall-side phase to all six legs. The test here
instead cancels a common unit phase on the two vector legs, and leaves separate
wall-side phases on the two spinor classes. The remaining phase is
conj(u1*u2)^2, or conj(u)^4 if the two classes share u. The uniform six-leg
ansatz and this mixed ansatz are different premises, not two values for one
operator. No operator tested above selects u1 or u2. The same algebra holds
for quark and lepton moduli. Neither a physical sector flux nor a CKM/PMNS
basis map is selected by it; LinkFlux already notes that even a non-real
flux with uniform class weights need not give mixing CP violation.
-/

/-- A common vector phase cancels; four wall-side node phases remain. -/
theorem mixed_flux (a0 b0 a1 b1 a2 b2 : ℝ) (w u1 u2 : ℂ)
    (hw : w * conj w = 1) :
    (-LinkFlux.kronC ((a0 : ℂ)*w) ((b0 : ℂ)*w) a0 b0) *
    (-LinkFlux.kronC ((a1 : ℂ)*conj u1) ((b1 : ℂ)*u1) a1 b1) *
    (-LinkFlux.kronC ((a2 : ℂ)*conj u2) ((b2 : ℂ)*u2) a2 b2) =
    ((a0*b0/(a0+b0) * (a1*b1/(a1+b1)) * (a2*b2/(a2+b2)) : ℝ) : ℂ) *
      conj (u1*u2)^2 := by
  rw [LinkFlux.class_phase_cancels _ _ w hw, LinkFlux.kronC_real]
  simp only [LinkFlux.kronC, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- Equal node phases leave four copies. This still supplies no value for u. -/
theorem four_node_legs (u : ℂ) : conj (u*u)^2 = conj u ^ 4 := by
  rw [map_mul]
  ring

/-! ## The proposed period 21
The direction register has five labels and the packet has sixteen. Their
sum is a count, not a successor or temporal evolution. `StrangeCarrier`
counts five occupied addresses and 167 residual addresses, not a 21-step
spinor motion. The exact tool census checks all six native CarrierWeyl
operations on both spinor classes (orbit lengths one, two or four), the
unmarked 43-ring, the one-marker 86-cycle and every two-marker arc.
None of those prescribed permutations has a minimal orbit of length 21.
This is not a no-go for an unconstructed node operator or an arbitrary
continuous-time evolution. In particular, supplying a pulse duration can
produce many phases, but it supplies no period-selection principle.

The conditional clock test below adds no new dynamics: if each tick advances
the actual 43-state clock once, a full state cannot return at tick 21. A
projected carrier return that ignores that clock would need its own proof.
-/

/-- A full state carrying an advancing 43-clock cannot return after 21 ticks. -/
theorem clock_forbids_21 {X : Type*} (clock : X → ZMod 43) (step : X → X)
    (advance : ∀ x, clock (step x) = clock x + 1) (x : X) :
    (step^[21]) x ≠ x := by
  have iter : ∀ n : ℕ, ∀ y, clock ((step^[n]) y) = clock y + n := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', advance, ih]
      push_cast
      ring
  intro h
  have he := iter 21 x
  rw [h] at he
  have hz : (21 : ZMod 43) = 0 := by
    have he' : clock x + 21 = clock x + 0 := by simpa using he.symm
    exact add_left_cancel he'
  exact (by decide : (21 : ZMod 43) ≠ 0) hz

/-! ## Ranked next tests and existing machinery
1. Protocol/Map: a selected node path, eigenline and transport connection.
   `WalkSpinTransport`, `PinAction`, `ParallelTransport` and `LinkFlux` contain
   lifts/transport algebra, but no node Berry connection. The specified spin
   word returns as minus identity, not a continuously selected phase. A
   node-to-spin transport intertwiner is needed before a Berry calculation.
2. Toll / Nested Rule 3: an independent fourth modulus from a two-passage
   B-mixing path. `Wolfenstein.Vtd_re` and `Vtd_im` are readouts of supplied
   CKM inputs, not an independent path. `fourth_modulus_cos` states what that
   missing modulus would determine; it leaves the orientation branch open.
3. Map / Reversible Encoding: a physical reference-phase boundary condition.
   `InformationTransfer.TransferChannel.phase` is a supplied field. At fixed
   cost its admissibility and rate ignore that phase (`channel_phase_free`).
   `InterferenceReadout.phase_probability`, `PhaseToRecord` and
   `CarrierPhaseResponse` compute responses to supplied phases. They select
   no phase; unconstrained positive phase-repair pricing prefers zero flag.
4. Nested Rule 3: a complex, frequency-dependent crossing impedance with an
   identified reference load. `ImpedanceMatching.reflection`, `MassInterfaceCavity`
   and `WallImpedanceModel` are real. They provide sign phases only. A reactive
   node response is not hidden in these budget or Schur-factorization laws.
5. Clock/Protocol: a selected carrier program, rate, duration and mode.
   `RootTransferPhase`, `OddCarrierPhase`, `CompletedCarrierPhase` and
   `CarrierPhaseComparison` already supply reconstructed phase circuits.
   Their phase is gap(p)*t or a specified quarter-time program; they do not
   select a node event. The clock and orbit tests above supply no period 21.

The tool runs all the cheap algebra/orbit tests without a data fit. Existing
`mixing_candidates_check.py` performs fits, so it is not used by this audit.
A non-real incidence flux alone also need not give observable mixing CP:
`LinkFlux`'s equal-weight sector circulants have a common eigenbasis.
-/

/-- A channel's supplied phase changes neither fixed-cost rate nor admission. -/
theorem channel_phase_free
    (c : PersistenceMechanics.InformationTransfer.TransferChannel)
    (beta available phi theta : ℝ) :
    ({c with phase := phi}.rate beta = {c with phase := theta}.rate beta) ∧
    ({c with phase := phi}.admissible available ↔
      {c with phase := theta}.admissible available) := by
  constructor
  · change c.margin * Complex.normSq
        (PersistenceMechanics.EffectiveAction.amplitude phi beta c.cost) =
      c.margin * Complex.normSq
        (PersistenceMechanics.EffectiveAction.amplitude theta beta c.cost)
    rw [PersistenceMechanics.EffectiveAction.amplitude_normSq,
      PersistenceMechanics.EffectiveAction.amplitude_normSq]
  · rfl

/-- A genuinely independent squared modulus fixes cosine, not its sign branch.
For exact CKM Vtd take A=s12*s23 and B=c12*c23*s13. The leading event
corner uses its own corresponding coefficients. No modulus is supplied here. -/
theorem fourth_modulus_cos (A B q c : ℝ) (hn : A*B ≠ 0)
    (h : q = A^2+B^2-2*A*B*c) : c = (A^2+B^2-q)/(2*A*B) := by
  have hd : 2*A*B ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero (by norm_num) hn
  apply (eq_div_iff hd).mpr
  nlinarith [h]

end ParticleTransfer.NodeHopPhase
