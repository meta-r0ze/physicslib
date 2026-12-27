import E8Action.Entanglement
import E8Action.Execution.RestProtocol
import PersistenceMechanics.JointParts

/-!
# Two whole nodes in one entangled state

Two carriers rest, each on the two walls. The rest update `ReferenceDetuning.Hw d 0` has two modes with the rate `√(d² + 1)`, one for each spin (`modes_rate`). `joint d c` puts the first carrier in the mode `i` and the second in the mode `j` with the amplitude `c i j`.

**Where are they?** `Hw d 0` is the block with the momentum zero. It has no hop in space. So there are two readings.
* **In the lattice with its hops** a rest record is a wave on all places alike (`E8Transitions.OneToTwo.wall_not_at_a_place`), and the two carriers share it. For carriers `c` is then the singlet (`Entanglement.shared_mode`).
* **At two sites** only on a premise: that nothing hops between the sites, or that something holds each carrier at its site. Below, "its own site" is on this premise. It is not derived.

**Both ends are whole nodes, also when they are entangled.**
* `both_held`: for each `c` both ends are held, each by the hop of its own site.
* `end_lasts`: each state of one end that goes with a state of the other one is a rest record with all six pillars, and its Protocol is the hop between its own two walls. No link between the sites is used.
* `view_lasts`: both ends are readings of one state under one update (`joint_orbit`), and each of the two readings persists. `singlet_two_nodes`: the singlet has both.
* `joint_plain`: the whole is entangled exactly if `c` is. `singlet_entangled`: for the singlet it is.
* `end_mixed`: then no end has a state of its own. **So a node needs no pure state. It needs that each of its possible states turns at one rate.**

**What is the whole's and what is the part's?**

| | Owner |
| --- | --- |
| Capacity, Margin, Map, Protocol, Governor, Toll of each end | The end. The rest update of its own site |
| Which spin goes with which | The whole. No end can read it (`Entanglement.no_signalling`) |

**The bill.** `joint_bill`: the whole takes `2 √(d² + 1)` for each `c`. This is the bill of two nodes that are not entangled. So the common state costs nothing and saves nothing.

**One carrier on two sites is one node.** `spread_bill`: an amplitude that is spread over sites in any way takes `√(d² + 1)` once. So the bill tells one node on two sites from two nodes, and the number of sites does not.

**What a division has to supply.** `no_free_division`: an update that keeps the generator of the whole takes no state with the rate `√(d² + 1)` to one with twice this rate. So for two nodes at rest out of one, two things have to come in: a second carrier, since the number of full cells is kept (`NativeCarrierState.occupation_preserved`), and the rate `√(d² + 1)` once more. A second hop between the walls does not have to be supplied. It is a part of the update.

**Not shown here:** an event that brings them in.
-/

noncomputable section
namespace E8Action.Execution.JointRest
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars PersistenceMechanics.JointParts PersistenceMechanics.Execution ConcreteFermion RestProtocol

/-- The two rest modes, one for each spin. The first one is `RestProtocol.restMode`. -/
def modes (d : ℝ) : Matrix Sites (Fin 2) ℂ := fun x i =>
  Sum.elim ![if i = 0 then (d : ℂ) / restEnergy d else 0, if i = 1 then (d : ℂ) / restEnergy d else 0, if i = 0 then 1 else 0, if i = 1 then 1 else 0]
    ![if i = 0 then -1 / (restEnergy d : ℂ) else 0, if i = 1 then -1 / (restEnergy d : ℂ) else 0, 0, 0] x

theorem modes_first (d : ℝ) : (fun x => modes d x 0) = restMode d := by
  funext x; rcases x with x | x <;> fin_cases x <;> simp [modes, restMode]

/-- **Both spins turn at one rate.** -/
theorem modes_rate (d : ℝ) : ReferenceDetuning.Hw d 0 * modes d = (restEnergy d : ℂ) • modes d := by
  have hE : (restEnergy d : ℂ) ≠ 0 := by exact_mod_cast (restEnergy_pos d).ne'
  have hE2 : (restEnergy d : ℂ) ^ 2 = (d : ℂ) ^ 2 + 1 := by exact_mod_cast restEnergy_sq d
  suffices col : ∀ i, ReferenceDetuning.Hw d 0 *ᵥ (fun x => modes d x i) = (restEnergy d : ℂ) • fun x => modes d x i by
    ext x i; exact congrFun (col i) x
  intro i
  ext x
  rcases x with x | x <;> fin_cases x <;> fin_cases i <;>
    simp [modes, ReferenceDetuning.Hw, beta, gamma, DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, fromBlocks, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fintype.sum_sum_type,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply]
  all_goals (try field_simp)
  all_goals first
    | linear_combination hE2
    | linear_combination (-1 : ℂ) * hE2
    | linear_combination (-2 : ℂ) * hE2
    | linear_combination (2 : ℂ) * hE2
    | linear_combination (0 : ℂ) * hE2

/-- Reads the spin back from the second half of the first wall. -/
def spinOf : Matrix (Fin 2) Sites ℂ := fun i x => if x = Sum.inl (Fin.natAdd 2 i) then 1 else 0

theorem spinOf_modes (d : ℝ) : spinOf * modes d = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (Fin.natAdd 2 i))]
  · fin_cases i <;> fin_cases j <;> simp [spinOf, modes, Fin.natAdd]
  · intro x _ h
    rw [show spinOf i x = 0 from ite_eq_right h, zero_mul]
  · simp

/-- The spins of `Entanglement.singlet`, as a table. -/
def singlet : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of Entanglement.singlet

/-- Two carriers at rest, with the amplitude `c` of their spins. -/
def joint (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Sites Sites ℂ := modes d * c * (modes d)ᵀ

/-- **Both ends are held, for each `c`.** -/
theorem both_held (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) : Held (ReferenceDetuning.Hw d 0) (joint d c) (restEnergy d) ∧ Held (ReferenceDetuning.Hw d 0) (joint d c)ᵀ (restEnergy d) := by
  refine ⟨dressed_held (modes_rate d) c _, ?_⟩
  have : (joint d c)ᵀ = modes d * cᵀ * (modes d)ᵀ := by simp only [joint, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [this]; exact dressed_held (modes_rate d) cᵀ _

/-- **The whole is entangled exactly if the spins are.** -/
theorem joint_plain (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) : Plain (joint d c) ↔ Plain c := dressed_plain (spinOf_modes d) (spinOf_modes d) c

theorem singlet_entangled (d : ℝ) : ¬Plain (joint d singlet) := by
  rw [joint_plain]
  rintro ⟨u, v, e⟩
  exact Entanglement.singlet_not_product ⟨u, v, fun i j => congrFun (congrFun e i) j⟩

/-- **The bill of the whole is that of two nodes, for each `c`.** -/
theorem joint_bill (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) : ReferenceDetuning.Hw d 0 * joint d c + joint d c * (ReferenceDetuning.Hw d 0)ᵀ = ((2 * restEnergy d : ℝ) : ℂ) • joint d c := by
  rw [bill_adds (both_held d c).1 (both_held d c).2]; push_cast; ring_nf

/-! ## Each end is a rest record -/

/-- The pair of the walls for the spin `i`: the part of the first wall that `β` keeps, and the second wall. -/
def wallPair (i : Fin 2) (v : Sites → ℂ) : Fin 2 → ℂ := ![v (Sum.inl (Fin.castAdd 2 i)) + v (Sum.inl (Fin.natAdd 2 i)), v (Sum.inr (Fin.castAdd 2 i))]

/-- **Without the hop the two walls turn apart**, for each spin. -/
theorem no_hop_pair (i : Fin 2) (d t : ℝ) (v : Sites → ℂ) : wallPair i (noHop d t *ᵥ v) = uncoupled d 0 (wallPair i v) t := by
  funext k
  fin_cases i <;> fin_cases k <;> simp only [wallPair, uncoupled, exp_phase] <;>
    simp [noHop, LocalUnitary.rotation, beta, fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.natAdd, Fin.castAdd] <;> ring

theorem wallPair_modes (i : Fin 2) (d : ℝ) (x : Fin 2 → ℂ) (h : x i ≠ 0) : wallPair i (modes d *ᵥ x) 0 ≠ 0 ∧ wallPair i (modes d *ᵥ x) 1 ≠ 0 := by
  have hpos := restEnergy_pos d
  have hE : (restEnergy d : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlt : |d| < restEnergy d := by rw [restEnergy, Real.lt_sqrt (abs_nonneg d), sq_abs]; linarith
  have hs : (d : ℂ) / restEnergy d + 1 ≠ 0 := by
    have : 0 < d / restEnergy d + 1 := by rw [div_add_one hpos.ne']; exact div_pos (by linarith [neg_abs_le d]) hpos
    exact_mod_cast this.ne'
  have a : wallPair i (modes d *ᵥ x) 0 = ((d : ℂ) / restEnergy d + 1) * x i := by
    fin_cases i <;> simp [wallPair, modes, Matrix.mulVec, dotProduct, Fin.natAdd, Fin.castAdd] <;> ring
  have b : wallPair i (modes d *ᵥ x) 1 = -1 / (restEnergy d : ℂ) * x i := by
    fin_cases i <;> simp [wallPair, modes, Matrix.mulVec, dotProduct, Fin.castAdd]
  rw [a, b]
  exact ⟨mul_ne_zero hs h, mul_ne_zero (div_ne_zero (by norm_num) hE) h⟩

/-- The Protocol of one end: the two walls of its site, with the hop of the strength `s`. Without the hop it is the update `noHop`. -/
def endProtocol (i : Fin 2) (d : ℝ) (hd : d ≠ 0) (s : ℝ) (x : Fin 2 → ℂ) (h : x i ≠ 0) : UnitaryProtocol where
  a := d
  b := 0
  different := hd
  J := (s : ℂ)
  v := wallPair i (modes d *ᵥ x)
  both := wallPair_modes i d x h
  flow := if s = 0 then fun t => wallPair i (noHop d t *ᵥ (modes d *ᵥ x)) else eigenmode (restEnergy d) (wallPair i (modes d *ᵥ x))
  flow_uncoupled := by
    intro hJ
    simp only [Complex.ofReal_eq_zero.mp hJ, ↓reduceIte]
    funext t; exact no_hop_pair i d t _

theorem mode_of (d : ℝ) (x : Fin 2 → ℂ) : ReferenceDetuning.Hw d 0 *ᵥ (modes d *ᵥ x) = (restEnergy d : ℂ) • (modes d *ᵥ x) := by
  rw [mulVec_mulVec, modes_rate, smul_mulVec]

theorem mode_pos (d : ℝ) (x : Fin 2 → ℂ) (h : modes d *ᵥ x ≠ 0) : 0 < CommonResponse.nsq (modes d *ᵥ x) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  rw [ModeRecord.nsq_eq]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨k, Finset.mem_univ _, Complex.normSq_pos.2 hk⟩

/-- **Each end is a node that lasts.** Take any state `φ` of the other end that this end has an amplitude with. The state of this end is a mode of its own site, and it is an admitted record with all six pillars. Its pair are its own two walls. -/
theorem end_lasts (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (small : restEnergy d * τ ≤ Real.pi) (c : Matrix (Fin 2) (Fin 2) ℂ) (φ : Sites → ℂ) (h : joint d c *ᵥ φ ≠ 0) :
    ∃ x : AdmittedExecution ℝ UnitaryProtocol, ∃ (sub : x.Sub = (ℕ × (Sites → ℂ))), cast sub x.start = (0, joint d c *ᵥ φ) ∧ x.model.demand = restEnergy d * τ ∧ x.Persists ∧
      Capacity x.model ∧ Margin x.model ∧ Map x.model ∧ Protocol x.model ∧ Toll x.model ∧ Governor x.model := by
  let y : Fin 2 → ℂ := (c * (modes d)ᵀ) *ᵥ φ
  have e : joint d c *ᵥ φ = modes d *ᵥ y := by rw [joint, Matrix.mul_assoc, ← mulVec_mulVec]
  rw [e] at h ⊢
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra no; push Not at no
    exact h (by rw [show y = 0 from funext no, mulVec_zero])
  let p := endProtocol i d hd 1 y hi
  have hp : p.Coherent := by
    show LockedRatio p.flow
    have : p.flow = eigenmode (restEnergy d) (wallPair i (modes d *ᵥ y)) := by simp [p, endProtocol]
    rw [this]; exact eigenmode_locked _ _
  let x := ModeRecord.modeRecord (ReferenceDetuning.Hw d 0) (modes d *ᵥ y) (restEnergy d) (mode_of d y) (mode_pos d y h) p τ (mul_pos (restEnergy_pos d) hτ)
  have lasts : x.Persists := RestExecution.restExecution_persists p hp _ (mul_pos (restEnergy_pos d) hτ) small
  exact ⟨x, rfl, rfl, rfl, lasts, x.six_pillars lasts⟩

/-- One tick of the whole: each site does its own rest update. -/
def jointTick (d τ : ℝ) (s : ℕ × Matrix Sites Sites ℂ) : ℕ × Matrix Sites Sites ℂ :=
  (s.1 + 1, ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * s.2 * (ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ)ᵀ)

/-- The phase of one end after `t` ticks. -/
def phase (d τ : ℝ) (t : ℕ) : ℂ := Complex.exp (((-(restEnergy d * τ * t) : ℝ) : ℂ) * Complex.I)

theorem modes_tick (d τ : ℝ) : ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * modes d = phase d τ 1 • modes d := by
  ext x i
  have col : ReferenceDetuning.Hw d 0 *ᵥ (fun x => modes d x i) = (restEnergy d : ℂ) • fun x => modes d x i := by
    funext x; exact congrFun (congrFun (modes_rate d) x) i
  have := congrFun (ModeRecord.modeUpdate_mode _ _ (restEnergy d) τ col) x
  rw [show phase d τ 1 = Complex.exp (((-(restEnergy d * τ) : ℝ) : ℂ) * Complex.I) by simp [phase]]
  exact this

/-- **The orbit of the whole.** Both ends turn, and the amplitude `c` of the spins stays. -/
theorem joint_orbit (d τ : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) : (jointTick d τ)^[t] (0, joint d c) = (t, (phase d τ t * phase d τ t) • joint d c) := by
  have one : ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * joint d c * (ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ)ᵀ = (phase d τ 1 * phase d τ 1) • joint d c := by
    have a : ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * joint d c * (ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ)ᵀ =
        (ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * modes d) * c * (ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ * modes d)ᵀ := by
      simp only [joint, transpose_mul, Matrix.mul_assoc]
    rw [a, modes_tick, transpose_smul, smul_mul, smul_mul, Matrix.mul_smul, smul_smul]; rfl
  have add (t : ℕ) : phase d τ (t + 1) = phase d τ t * phase d τ 1 := by
    rw [phase, phase, phase, ← Complex.exp_add]; congr 1; push_cast; ring
  induction t with
  | zero => simp [phase]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, jointTick, Matrix.mul_smul, smul_mul, one, smul_smul, add t]
    dsimp only
    congr 2; ring

/-- **One end, read from the state of the whole.** `flip` says which end. `φ` is the state of the other one, and `i` a spin that then occurs here. -/
def view (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (c : Matrix (Fin 2) (Fin 2) ℂ) (flip : Bool) (φ : Sites → ℂ) (i : Fin 2)
    (h : (((if flip then cᵀ else c) * (modes d)ᵀ) *ᵥ φ) i ≠ 0) (pos : 0 < CommonResponse.nsq ((if flip then (joint d c)ᵀ else joint d c) *ᵥ φ)) : AdmittedExecution ℝ UnitaryProtocol where
  Sub := ℕ × Matrix Sites Sites ℂ
  tick := jointTick d τ
  start := (0, joint d c)
  read s := ⟨(s.1 : ℝ) * (Real.pi - restEnergy d * τ), 0, restEnergy d * τ, CommonResponse.nsq ((if flip then s.2ᵀ else s.2) *ᵥ φ) / CommonResponse.nsq ((if flip then (joint d c)ᵀ else joint d c) *ᵥ φ)⟩
  model := RestExecution.model (endProtocol i d hd 1 _ h) (restEnergy d * τ) (mul_pos (restEnergy_pos d) hτ)
  reads_trace := fun t => by
    have u : Complex.normSq (phase d τ t * phase d τ t) = 1 := by
      have : Complex.normSq (phase d τ t) = 1 := by rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [Complex.normSq_mul, this, one_mul]
    rw [joint_orbit]
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, transpose_smul, smul_mulVec, ModeRecord.nsq_smul, u, one_mul] at pos ⊢ <;>
      rw [div_self pos.ne'] <;> rfl

/-- **Both nodes on one orbit.** The two ends are two readings of one state of the whole under one update, and each reading persists. -/
theorem view_lasts (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (small : restEnergy d * τ ≤ Real.pi) (c : Matrix (Fin 2) (Fin 2) ℂ) (flip : Bool) (φ : Sites → ℂ) (i : Fin 2) (h) (pos) :
    (view d hd τ hτ c flip φ i h pos).Persists := by
  refine RestExecution.restExecution_persists _ ?_ _ (mul_pos (restEnergy_pos d) hτ) small
  show LockedRatio (endProtocol i d hd 1 _ h).flow
  have : (endProtocol i d hd 1 _ h).flow = eigenmode (restEnergy d) (wallPair i (modes d *ᵥ (((if flip then cᵀ else c) * (modes d)ᵀ) *ᵥ φ))) := by simp [endProtocol]
  rw [this]; exact eigenmode_locked _ _

/-- **The singlet is two nodes.** Each end has such a reading. -/
theorem singlet_two_nodes (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (small : restEnergy d * τ ≤ Real.pi) (flip : Bool) :
    ∃ φ i h pos, (view d hd τ hτ singlet flip φ i h pos).Persists := by
  let φ : Sites → ℂ := Pi.single (Sum.inl 2) 1
  have f0 : (modes d)ᵀ *ᵥ φ = ![1, 0] := by
    funext i; fin_cases i <;> simp [φ, modes]
  have h : (((if flip then singletᵀ else singlet) * (modes d)ᵀ) *ᵥ φ) 1 ≠ 0 := by
    rw [← mulVec_mulVec, f0]
    cases flip <;> simp [singlet, Entanglement.singlet, Matrix.mulVec, dotProduct, Entanglement.rootHalf_ne_zero]
  have e : (if flip then (joint d singlet)ᵀ else joint d singlet) *ᵥ φ = modes d *ᵥ (((if flip then singletᵀ else singlet) * (modes d)ᵀ) *ᵥ φ) := by
    cases flip <;> simp [joint, Matrix.mul_assoc]
  have pos : 0 < CommonResponse.nsq ((if flip then (joint d singlet)ᵀ else joint d singlet) *ᵥ φ) := by
    rw [e]
    refine mode_pos d _ fun z => (wallPair_modes 1 d _ h).1 ?_
    rw [z]; simp [wallPair]
  exact ⟨φ, 1, h, pos, view_lasts d hd τ hτ small singlet flip φ 1 h pos⟩

/-- **In the singlet no end has a state of its own**: what one end is by itself is no product `u ū`. -/
theorem end_mixed (d : ℝ) : ¬Plain (first (joint d singlet)) := by
  rintro ⟨u, v, e⟩
  -- read the two spins of this end
  have r : spinOf * first (joint d singlet) * spinOfᴴ = first (singlet * (modes d)ᵀ) := by
    have : spinOf * joint d singlet = singlet * (modes d)ᵀ := by
      rw [joint, Matrix.mul_assoc, ← Matrix.mul_assoc spinOf, spinOf_modes, Matrix.one_mul]
    simp only [first, ← this, conjTranspose_mul, Matrix.mul_assoc]
  have g : (modes d)ᵀ * ((modes d)ᵀ)ᴴ = (2 : ℂ) • 1 := by
    have hE : (restEnergy d : ℂ) ≠ 0 := by exact_mod_cast (restEnergy_pos d).ne'
    have hE2 : (restEnergy d : ℂ) ^ 2 = (d : ℂ) ^ 2 + 1 := by exact_mod_cast restEnergy_sq d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [modes, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
    all_goals field_simp
    all_goals linear_combination (-1 : ℂ) * hE2
  have s : singlet * singletᴴ = (1 / 2 : ℂ) • 1 := by
    have hh : (starRingEnd ℂ) Entanglement.rootHalf = Entanglement.rootHalf := Complex.conj_ofReal _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [singlet, Entanglement.singlet, Matrix.mul_apply, Fin.sum_univ_two, hh, Entanglement.rootHalf_sq]
  have one : first (singlet * (modes d)ᵀ) = 1 := by
    rw [first, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (modes d)ᵀ, g, smul_mul, Matrix.one_mul, Matrix.mul_smul, s, smul_smul]
    norm_num
  rw [one, e, mul_vecMulVec, vecMulVec_mul] at r
  have d0 := congrArg det r
  rw [det_one, det_fin_two] at d0
  simp only [vecMulVec_apply] at d0
  exact zero_ne_one (by rw [← d0]; ring)

/-! ## One carrier on many sites -/

/-- **One carrier that is spread over sites takes the bill of one node**, for each amplitude `f` of the sites. -/
theorem spread_bill {X : Type*} (d : ℝ) (f : X → ℂ) (x : Fin 2 → ℂ) : ReferenceDetuning.Hw d 0 * vecMulVec (modes d *ᵥ x) f = (restEnergy d : ℂ) • vecMulVec (modes d *ᵥ x) f := by
  rw [mul_vecMulVec, mode_of, smul_vecMulVec]

/-- **No free division.** `H` is the generator of the whole and `U` an update that keeps it. A state with the rate of one node at rest does not become one with the rate of two. -/
theorem no_free_division {A : Type*} [Fintype A] [DecidableEq A] {H U : Matrix A A ℂ} (comm : H * U = U * H) (d : ℝ) {ψ : A → ℂ} (one : H *ᵥ ψ = (restEnergy d : ℂ) • ψ) (ne : U *ᵥ ψ ≠ 0) :
    H *ᵥ (U *ᵥ ψ) ≠ ((2 * restEnergy d : ℝ) : ℂ) • (U *ᵥ ψ) := fun two => by
  have := rate_kept comm one two ne
  have := Complex.ofReal_injective this
  linarith [restEnergy_pos d]

end E8Action.Execution.JointRest
