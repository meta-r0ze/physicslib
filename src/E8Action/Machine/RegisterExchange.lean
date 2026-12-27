import E8Action.Machine.RegisterInteraction
import E8Action.Machine.RegisterControl
import E8Action.Machine.CarrierRootGate
import PersistenceMechanics.KeptMove

/-!
# Two carriers in one act, on the registers that are there

`IndependentRegisters` has two banks of slots with one full slot each. What of an act on two carriers do they already give?

| Act | Have the registers it? | Do programs of relabelings give it? |
| --- | --- | --- |
| Turn one carrier by a root pulse | Yes (`RegisterHamiltonian`, `CarrierRootGate`) | Yes, as a sum of relabelings |
| **One pulse for the pair**, `(1 + i R ⊗ S)/√2` | **Yes: it is an evolution of `RegisterInteraction` for a fixed time** (`gate_is_evolution`, `pulse_realized`, `root_pulse`) | Yes |
| **Both turn if the sum of their labels stays, and neither if not** (`exchange`) | **Yes** (`exchange_realized`, by `RegisterControl`) | **No** (`carrier_exchange`) |

**The pulse** ties two carriers that were apart (`pulse_ties`), and turns of each alone never do (`each_alone`, `exchanged`). It asks nothing.

**The exchange** is the step of `PersistenceMechanics.KeptMove`. `carriers_ask`: on the carriers of E8 with one root for both, some pairs exchange a step and some are refused.

**Why no program gives it.** `programs_level`, `evolution_level`: sums, products, adjoints and evolutions of relabelings of the two banks all leave one table alone, the one that treats all labels of the first bank alike. `no_program`: a move of the second carrier that looks at the label of the first changes this table. This holds for all relabelings and not only for roots. Pulses of the pair are programs too, so chains of them do not help.

**So nothing is missing in the registers.** `RegisterControl` takes any permutation of pairs, and `RegisterInteraction` any two Hermitian tables. That is also why they choose nothing: the permutation is supplied. The rule of `Admission` lets each local unitary in, so it does not choose either. **What is missing is a reason why the tick runs this one.**

**Premises.** Those of `IndependentRegisters`: two banks, one full slot in each, and that a coherent act on them is allowed. That two carriers at one place sit in two such banks is a premise too.
-/

noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
namespace E8Action.RegisterExchange
open Matrix NativeObservation IndependentRegisters CoherentPreparation
open scoped Kronecker
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-! ## The pulse of a pair is an evolution that the registers have -/

/-- An eighth of a turn of an involution is its quarter gate. -/
theorem gate_is_evolution {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (h : P * P = 1) :
    NormedSpace.exp ((-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) • P) = quarterGate P := by
  have s : (-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) • P = (Complex.I * (Real.pi / 4 : ℝ)) • InvolutionSpectral.plus P + (-(Complex.I * (Real.pi / 4 : ℝ))) • InvolutionSpectral.minus P := by
    unfold InvolutionSpectral.plus InvolutionSpectral.minus; push_cast; module
  have r : ((1 / √2 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
    congr 1; have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); field_simp; nlinarith
  have e1 : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) = ((√2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have e2 : Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) = ((√2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [show -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  rw [s, InvolutionSpectral.exp_sectors P h, e1, e2, quarterGate, r]
  unfold InvolutionSpectral.plus InvolutionSpectral.minus
  module

/-- **The evolution of `RegisterInteraction` for the time `−π/4` is the pulse of the pair**, read on two banks with one full slot each. It loses nothing on all states of the banks, and it keeps the number of full slots. -/
theorem pulse_realized {R : Matrix a a ℂ} {S : Matrix b b ℂ} (hR : R.IsHermitian) (hS : S.IsHermitian) (R2 : R * R = 1) (S2 : S * S = 1) :
    let U := NormedSpace.exp ((-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) • RegisterInteraction.interaction R S)
    Obs embedding U (quarterGate (R ⊗ₖ S)) ∧ U ∈ unitary _ ∧ U * diagonal (fun q => (occupied q : ℂ)) = diagonal (fun q => (occupied q : ℂ)) * U := by
  intro U
  refine ⟨?_, RegisterInteraction.evolution_unitary R S _, RegisterInteraction.evolution_occupation R S _⟩
  rw [← gate_is_evolution (R ⊗ₖ S) (by rw [← mul_kronecker_mul, R2, S2, one_kronecker_one])]
  exact NativeObservation.exp (RegisterInteraction.observed R S hR hS) _

open CarrierEvents CarrierWeyl in
/-- **For two roots of E8 on two banks of carriers.** -/
theorem root_pulse (c e : Fin 3) (j k : Fin 4) :
    Obs embedding (NormedSpace.exp ((-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) • RegisterInteraction.interaction ((simple c j).permMatrix ℂ) ((simple e k).permMatrix ℂ)))
      (quarterGate ((simple c j).permMatrix ℂ ⊗ₖ (simple e k).permMatrix ℂ)) :=
  (pulse_realized (CarrierRootGate.root_hermitian c j) (CarrierRootGate.root_hermitian e k) (CarrierRootGate.root_involution c j) (CarrierRootGate.root_involution e k)).1

/-! ## It ties two carriers, and turns of each alone do not -/

/-- The amplitude of two carriers is a product: each has a state of its own. -/
def Apart (ψ : a × b → ℂ) : Prop := ∀ i j k l, ψ (i, k) * ψ (j, l) = ψ (i, l) * ψ (j, k)

omit [DecidableEq a] [DecidableEq b] in
/-- **Each carrier by itself** keeps it, for all tables `U` and `V`. -/
theorem each_alone (U : Matrix a a ℂ) (V : Matrix b b ℂ) {ψ : a × b → ℂ} (h : Apart ψ) : Apart ((U ⊗ₖ V) *ᵥ ψ) := by
  intro i j k l
  have two (p r : a) (q s : b) : ((U ⊗ₖ V) *ᵥ ψ) (p, q) * ((U ⊗ₖ V) *ᵥ ψ) (r, s) = ∑ x, ∑ x', ∑ y, ∑ y', U p x * U r x' * V q y * V s y' * (ψ (x, y) * ψ (x', y')) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  rw [two, two]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by rw [h x x' y' y]; ring

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
/-- So does the exchange of the two. -/
theorem exchanged {ψ : a × b → ℂ} (h : Apart ψ) : Apart fun p : b × a => ψ p.swap := fun i j k l => by
  simp only [Prod.swap_prod_mk]; rw [h k l i j, mul_comm]

/-- **One pulse for the pair ties two carriers that were apart**, if both exchanges move them. -/
theorem pulse_ties (e : Equiv.Perm a) (f : Equiv.Perm b) {i : a} {k : b} (hi : e i ≠ i) (hk : f k ≠ k) :
    Apart (Pi.single (i, k) (1 : ℂ)) ∧ ¬Apart (quarterGate ((e⁻¹).permMatrix ℂ ⊗ₖ (f⁻¹).permMatrix ℂ) *ᵥ Pi.single (i, k) 1) := by
  constructor
  · intro p q r s
    simp only [Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  · intro h
    have v (x : a) (y : b) : (quarterGate ((e⁻¹).permMatrix ℂ ⊗ₖ (f⁻¹).permMatrix ℂ) *ᵥ Pi.single (i, k) 1) (x, y) =
        ((1 / √2 : ℝ) : ℂ) * ((if x = i ∧ y = k then 1 else 0) + Complex.I * if x = e i ∧ y = f k then 1 else 0) := by
      have p (x y) : e⁻¹ x = y ↔ x = e y := Equiv.Perm.inv_eq_iff_eq.trans eq_comm |>.trans eq_comm
      have q (x y) : f⁻¹ x = y ↔ x = f y := Equiv.Perm.inv_eq_iff_eq.trans eq_comm |>.trans eq_comm
      rw [mulVec_single_one]
      simp only [col_apply, quarterGate, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, kroneckerMap_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, p, q, Prod.mk.injEq, smul_eq_mul]
      split_ifs <;> simp_all
    have := h i (e i) k (f k)
    rw [v, v, v, v] at this
    simp [hi, hk, Ne.symm hi, Ne.symm hk] at this

/-! ## An exchange that keeps a sum -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open PersistenceMechanics.KeptMove in
/-- **Both carriers turn if the sum of their labels stays, and neither if not.** -/
def exchange (e : Equiv.Perm a) (f : Equiv.Perm b) (he : Function.Involutive e) (hf : Function.Involutive f) (u : a → G) (v : b → G) : Equiv.Perm (a × b) :=
  Function.Involutive.toPerm (kept (Prod.map e f) fun p => u p.1 + v p.2) (kept_back _ fun p => by simp [Prod.map, he p.1, hf p.2])

variable (e : Equiv.Perm a) (f : Equiv.Perm b) (he : Function.Involutive e) (hf : Function.Involutive f) (u : a → G) (v : b → G)

/-- **The registers have it**, on all states, with a readout, with the sum and the number of full slots kept, and it is its own inverse. -/
theorem exchange_realized :
    Obs embedding ((RegisterControl.extend (exchange e f he hf u v)).permMatrix ℂ) ((exchange e f he hf u v).permMatrix ℂ) ∧
      Function.Involutive (RegisterControl.extend (exchange e f he hf u v)) ∧ (∀ q, occupied (RegisterControl.extend (exchange e f he hf u v) q) = occupied q) ∧
      ∀ p, u (exchange e f he hf u v p).1 + v (exchange e f he hf u v p).2 = u p.1 + v p.2 :=
  ⟨RegisterControl.observed _, RegisterControl.extend_involutive _ (Function.Involutive.toPerm_involutive _), RegisterControl.occupation_conserved _, fun p => PersistenceMechanics.KeptMove.kept_reading _ (fun p : a × b => u p.1 + v p.2) p⟩

open CarrierEvents CarrierWeyl in
/-- **On the carriers of E8 it is a real condition**: with one simple root for both, some pairs exchange a step and some are refused although both would move. -/
theorem carriers_ask : (∃ p : Carrier 0 × Carrier 0, vector (simple 0 1 p.1) + vector (simple 0 1 p.2) = vector p.1 + vector p.2 ∧ simple 0 1 p.1 ≠ p.1 ∧ simple 0 1 p.2 ≠ p.2) ∧
    ∃ p : Carrier 0 × Carrier 0, vector (simple 0 1 p.1) + vector (simple 0 1 p.2) ≠ vector p.1 + vector p.2 ∧ simple 0 1 p.1 ≠ p.1 ∧ simple 0 1 p.2 ≠ p.2 := by decide +kernel

/-! ## What programs of relabelings can not do -/

/-- All labels of the first bank alike. -/
def level : Matrix (a × b) (a × b) ℂ := (of fun _ _ => 1 : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ)

/-- **Each program of relabelings leaves this table alone**, with sums, products and adjoints, whatever the relabelings are. -/
theorem programs_level (p : RegisterPrograms.Program a b) : Commute (RegisterPrograms.product p) level := by
  have h : (level (a := a) (b := b)).IsHermitian := by
    unfold IsHermitian level; rw [conjTranspose_kronecker, conjTranspose_one]; congr 1; ext; simp
  induction p with
  | one => exact Commute.one_left _
  | gate e f =>
    change (e.permMatrix ℂ ⊗ₖ f.permMatrix ℂ) * level = level * (e.permMatrix ℂ ⊗ₖ f.permMatrix ℂ)
    unfold level
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  | add p q hp hq => exact hp.add_left hq
  | mul p q hp hq => exact hp.mul_left hq
  | smul z p hp => exact hp.smul_left z
  | adjoint p hp =>
    have := congrArg conjTranspose hp.eq
    rw [conjTranspose_mul, conjTranspose_mul, h.eq] at this
    exact this.symm

/-- The evolution of a program does not change this. -/
theorem evolution_level (p : RegisterPrograms.Program a b) (z : ℂ) : NormedSpace.exp (z • RegisterPrograms.product p) * level = level * NormedSpace.exp (z • RegisterPrograms.product p) :=
  RectangularEvolution.scaled _ _ _ (programs_level p).eq z

/-- **A move that looks at the first carrier does change it.** Let a permutation of pairs move `(i, k)` to another label of the second carrier, and leave `(j, k)`. Then it is no program, and no evolution of one. -/
theorem no_program (g : Equiv.Perm (a × b)) {i j : a} {k : b} (moves : (g (i, k)).2 ≠ k) (stays : g (j, k) = (j, k)) :
    ¬Commute (g.permMatrix ℂ) (level (a := a) (b := b)) := by
  intro h
  have hh := congrFun (congrFun h.eq (i, k)) (j, k)
  have l (x y : a × b) : level (a := a) (b := b) x y = if x.2 = y.2 then 1 else 0 := by simp [level, one_apply]
  rw [mul_apply, mul_apply] at hh
  simp only [l, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at hh
  have one : ∑ x : a × b, (if g (i, k) = x then (1 : ℂ) else 0) * (if x.2 = k then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases z : g (i, k) = x
    · subst z; rw [ite_eq_right moves, mul_zero]
    · rw [ite_eq_right z, zero_mul]
  have two : ∑ x : a × b, (if k = x.2 then (1 : ℂ) else 0) * (if g x = (j, k) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (j, k)]
    · simp [stays]
    · intro x _ hx
      have n : ¬g x = (j, k) := fun z => hx (g.injective (z.trans stays.symm))
      rw [ite_eq_right n, mul_zero]
    · simp
  rw [one, two] at hh
  exact zero_ne_one hh

open CarrierEvents CarrierWeyl in
/-- **So the exchange of two E8 carriers that keeps their sum is on the registers, and is no program of relabelings of each.** -/
theorem carrier_exchange (he : Function.Involutive (simple 0 1)) :
    ¬Commute ((exchange (simple 0 1) (simple 0 1) he he vector vector).permMatrix ℂ) (level (a := Carrier 0) (b := Carrier 0)) := by
  have : ∃ i j k : Carrier 0, (PersistenceMechanics.KeptMove.kept (Prod.map (simple 0 1) (simple 0 1)) (fun p => vector p.1 + vector p.2) (i, k)).2 ≠ k ∧
      PersistenceMechanics.KeptMove.kept (Prod.map (simple 0 1) (simple 0 1)) (fun p => vector p.1 + vector p.2) (j, k) = (j, k) := by unfold PersistenceMechanics.KeptMove.kept; decide +kernel
  obtain ⟨i, j, k, m, s⟩ := this
  exact no_program _ m s

end E8Action.RegisterExchange
