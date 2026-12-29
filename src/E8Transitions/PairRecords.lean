import E8Action.Execution.MovingRecord
import E8Transitions.PairBirth
import E8Transitions.OneToTwo
import E8Action.StateIdentification
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Are the two waves of a pair records?

`PairBirth` takes a carrier from a lower wave to an upper one. Four things are kept apart here, all on the one step `U = ForwardStep.pair μ k`.

| | Shown? |
| --- | --- |
| A lower wave of one step has a part in the upper waves of another | `PairBirth.opens` |
| A carrier goes over | `goes_up`: yes, if the links have the phases `θ` in one tick. The share is `1 − (mean θ)²` for each lower wave at rest, for each mass. `none_without`: with no phases on the links nothing goes over |
| Each of the two is a record that lasts | `both_last`: yes in motion, with all six pillars and a pair of its own |
| Each of the two is at a place | No. They are waves on all places (`OneToTwo.walk_not_at_a_place`) |

**The empty place is a record too, on the carriers around it.** `vacancy`: if all waves but one are taken, the state of the many carriers changes by the conjugate step, times one phase that the full state has too. `vacancy_wave`: so the missing lower wave with the phase `−ω` is a wave with the phase `+ω`. It is a reading of the many and not of a carrier. With no other carriers there is nothing to read.

**Protocol.** The two sectors turn with opposite phases if the wave moves, and the bridge `μ` holds them together (`blocks_turn`). The two parts of the pair have this each for itself. `rest_same_drive`: **at rest both sectors have the phase zero.** Then there are no unequal drives, and the test of Protocol has nothing to test. So the pair with the least phase, both at rest, is not covered by `both_last`.

**Where does the phase come from?** From the links. `goes_up` takes `θ` as given from outside, so it does not say what the links lose.
* `two_enough`: two waves of light head on have the phase and the momentum of a pair at rest, for each price from `cos² μ / 3` to `1/3`, if `μ ≤ π/3`. So `PairBirth.two_lights` does not hang on the end `1/3`, at which the light does not hold.
* `one_not_enough`: one wave of light never has it, for each price up to `1/3`.

**The way back.** `goes_down`: the inverse step takes the same share from the upper waves to the lower. Nothing is lost: the links get the phase back.

**The lower waves.** That they are taken comes from the choice of the least total phase (`PairBirth.least_filling`), with the sign of the phase counted. It is not forced by the step: `empty_also_stays`. And they are no store: from the state of least phase no event goes lower. `no_lower_record`: a lower wave by itself is no record of the library, since its bill would be below zero.
-/

noncomputable section
namespace E8Transitions.PairRecords
open Matrix E8Action E8Action.ForwardStep E8Action.LightPrice E8Action.TickLight E8Action.ConcreteFermion E8Action.Execution E8Transitions.PairBirth PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars PersistenceMechanics.Execution

/-! ## The step as a record -/

section general
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A wave of the step is a wave of its direction. -/
theorem direction_wave {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {ω η : ℝ} (hs : Real.sin ω ≠ 0) (hη : η = 1 ∨ η = -1) {v : m → ℂ} (h : U *ᵥ v = Complex.exp (-(Complex.I * (η * ω : ℝ))) • v) :
    direction U ω *ᵥ v = (η : ℂ) • v := by
  have s : (Real.sin ω : ℂ) ≠ 0 := by exact_mod_cast hs
  have back : Uᴴ *ᵥ v = Complex.exp (Complex.I * (η * ω : ℝ)) • v := by
    have : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hU, one_mulVec]
    rw [h, mulVec_smul] at this
    calc Uᴴ *ᵥ v = Complex.exp (Complex.I * (η * ω : ℝ)) • (Complex.exp (-(Complex.I * (η * ω : ℝ))) • Uᴴ *ᵥ v) := by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      _ = _ := by rw [this]
  rw [direction, smul_mulVec, sub_mulVec, h, back, ← sub_smul, smul_smul]
  congr 1
  have e : Complex.exp (-(Complex.I * (η * ω : ℝ))) - Complex.exp (Complex.I * (η * ω : ℝ)) = -(2 * Complex.I * Real.sin (η * ω)) := by
    have a : Complex.exp (Complex.I * (η * ω : ℝ)) = Complex.cos (η * ω : ℝ) + Complex.sin (η * ω : ℝ) * Complex.I := by rw [mul_comm, Complex.exp_mul_I]
    have b : Complex.exp (-(Complex.I * (η * ω : ℝ))) = Complex.cos (η * ω : ℝ) - Complex.sin (η * ω : ℝ) * Complex.I := by
      rw [show -(Complex.I * ((η * ω : ℝ) : ℂ)) = (-((η * ω : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [a, b, Complex.ofReal_sin]; ring
  rw [e]
  have t : Real.sin (η * ω) = η * Real.sin ω := by rcases hη with rfl | rfl <;> simp
  rw [t, Complex.ofReal_mul]
  generalize (Real.sin ω : ℂ) = S at s
  have : Complex.I / (2 * S) * -(2 * Complex.I * ((η : ℂ) * S)) = -(Complex.I ^ 2) * η * (S / S) := by ring
  rw [this, div_self s, Complex.I_sq]; ring

/-- **The step is the full update of the generator `ω N`** for one tick. -/
theorem step_is_update {m : Type} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {ω : ℝ} (hs : Real.sin ω ≠ 0) (h : U + Uᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1) :
    ModeRecord.modeUpdate ((ω : ℂ) • direction U ω) 1 = U := by
  rw [ModeRecord.modeUpdate, smul_smul, show -Complex.I * ((1 : ℝ) : ℂ) * (ω : ℂ) = Complex.I * ((-ω : ℝ) : ℂ) by push_cast; ring,
    E8Action.NativeObservation.exp_involution _ (direction_square hs hU h), LocalUnitary.rotation]
  conv_rhs => rw [split hs h]
  rw [Real.cos_neg, Real.sin_neg]; push_cast; module

/-- **All waves but one are taken.** The amplitudes of `n − 1` carriers in `n` waves are the minors, and these are the entries of `(adjugate U)ᵀ`. Up to the phase `det U` of the full state they change by the conjugate step. -/
theorem vacancy {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) : (adjugate U)ᵀ = U.det • U.map star := by
  have a : adjugate U * U = U.det • 1 := adjugate_mul U
  have b : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have : adjugate U = U.det • Uᴴ := by
    calc adjugate U = adjugate U * (U * Uᴴ) := by rw [b, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, a, smul_mul, Matrix.one_mul]
  rw [this, transpose_smul]; rfl

omit [DecidableEq m] in
/-- **A missing wave with the phase `−ω` is a wave with the phase `+ω`.** -/
theorem vacancy_wave {U : Matrix m m ℂ} {v : m → ℂ} {ω : ℝ} (h : U *ᵥ v = Complex.exp (Complex.I * ω) • v) : U.map star *ᵥ star v = Complex.exp (-(Complex.I * ω)) • star v := by
  funext i
  have := congrArg star (congrFun h i)
  simp only [mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply, smul_eq_mul] at this
  simp only [mulVec, dotProduct, map_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, this]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]; simp
end general

/-! ## The two sectors -/

/-- The phase factor of the first sector, without the bridge. The second one has the conjugate. -/
def z (k : Fin 3 → ℝ) : ℂ := mean k + Complex.I * Real.sqrt (1 - mean k ^ 2)

theorem room_of (k : Fin 3 → ℝ) : 0 ≤ 1 - mean k ^ 2 := by nlinarith [(mean_le k).1, (mean_le k).2]

/-- In motion there is a spin that turns with one of the two phases. -/
theorem spin_exists (k : Fin 3 → ℝ) : ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ turn k *ᵥ u = (Real.sqrt (1 - mean k ^ 2) : ℂ) • u := by
  let s : ℂ := (Real.sqrt (1 - mean k ^ 2) : ℝ)
  have ss : s * s = ((1 - mean k ^ 2 : ℝ) : ℂ) := by simp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (room_of k)]
  have q := turn_square k
  by_cases h : turn k + s • 1 = 0
  · have t : turn k = -(s • (1 : Spin)) := eq_neg_of_add_eq_zero_left h
    have tr : (turn k).trace = 0 := by simp [turn, five, trace, Fin.sum_univ_four]
    have s0 : s = 0 := by rw [t, trace_neg, trace_smul, trace_one] at tr; simpa using tr
    refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, ?_⟩
    change turn k *ᵥ _ = s • _
    rw [t, s0, zero_smul, neg_zero, zero_mulVec, zero_smul]
  · have : ∃ x, (turn k + s • 1) *ᵥ x ≠ 0 := by
      by_contra no; push Not at no
      exact h (by ext i j; simpa using congrFun (no (Pi.single j 1)) i)
    obtain ⟨x, hx⟩ := this
    refine ⟨_, hx, ?_⟩
    change turn k *ᵥ _ = s • _
    rw [mulVec_mulVec, mul_add, q, Matrix.mul_smul, Matrix.mul_one, ← ss, ← smul_mulVec, smul_add, smul_smul, add_comm]

/-- **The two sectors turn with opposite phases, and the bridge couples them.** -/
theorem blocks_turn (μ : ℝ) {k : Fin 3 → ℝ} {u : Fin 4 → ℂ} (hu : turn k *ᵥ u = (Real.sqrt (1 - mean k ^ 2) : ℂ) • u) (a b : ℂ) :
    pair μ k *ᵥ Sum.elim (a • u) (b • u) = Sum.elim ((z k * (Real.cos μ * a - Complex.I * Real.sin μ * b)) • u) ((star (z k) * (Real.cos μ * b - Complex.I * Real.sin μ * a)) • u) := by
  have w : walk k *ᵥ u = z k • u := by rw [walk, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hu, smul_smul, ← add_smul]; rfl
  have w' : (walk k)ᴴ *ᵥ u = star (z k) • u := by
    rw [walk_adjoint, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hu, smul_smul, ← sub_smul]
    congr 1; simp [z, sub_eq_add_neg]
  rw [pair_blocks, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, mulVec_smul, w, w', smul_smul, ← add_smul]
  congr 2 <;> ring

/-- **At rest neither sector turns.** -/
theorem rest_same_drive : z 0 = 1 ∧ star (z 0) = 1 := by
  have : mean 0 = 1 := by simp [mean]; norm_num
  simp [z, this]

/-- The amplitudes of the upper (`η = 1`) and of the lower (`η = −1`) wave in the two sectors. -/
def amp (μ : ℝ) (k : Fin 3 → ℝ) (ω η : ℝ) : Fin 2 → ℂ := ![Real.sin μ * z k, ((η * Real.sin ω + Real.cos μ * Real.sqrt (1 - mean k ^ 2) : ℝ) : ℂ)]

theorem amp_wave {μ : ℝ} {k : Fin 3 → ℝ} {ω η : ℝ} (hη : η = 1 ∨ η = -1) (hω : Real.cos ω = Real.cos μ * mean k) {u : Fin 4 → ℂ} (hu : turn k *ᵥ u = (Real.sqrt (1 - mean k ^ 2) : ℂ) • u) :
    pair μ k *ᵥ Sum.elim (amp μ k ω η 0 • u) (amp μ k ω η 1 • u) = Complex.exp (-(Complex.I * (η * ω : ℝ))) • Sum.elim (amp μ k ω η 0 • u) (amp μ k ω η 1 • u) := by
  have b : Complex.exp (-(Complex.I * (η * ω : ℝ))) = Real.cos ω - Complex.I * (η * Real.sin ω) := by
    rw [show -(Complex.I * ((η * ω : ℝ) : ℂ)) = (-((η * ω : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hη with rfl | rfl <;> simp <;> ring
  have ee : (η : ℂ) * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have i := Complex.I_sq
  have rr : ((Real.sqrt (1 - mean k ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (mean k : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (room_of k)]; push_cast; ring
  have c : (Real.cos ω : ℂ) = Real.cos μ * mean k := by exact_mod_cast hω
  have s1 : (Real.sin μ : ℂ) ^ 2 + (Real.cos μ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq μ
  have s2 : (Real.sin ω : ℂ) ^ 2 + (Real.cos ω : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ω
  have cz : star (z k) = mean k - Complex.I * Real.sqrt (1 - mean k ^ 2) := by simp [z, sub_eq_add_neg]
  rw [blocks_turn μ hu, b]
  funext x
  rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, ← mul_assoc] <;> congr 1
  · simp only [amp, z, cons_val_zero, cons_val_one, c, Complex.ofReal_add, Complex.ofReal_mul]; ring
  · rw [cz]
    simp only [amp, z, cons_val_zero, cons_val_one, Complex.ofReal_add, Complex.ofReal_mul]
    rw [c] at s2 ⊢
    generalize (Real.sqrt (1 - mean k ^ 2) : ℂ) = r at *
    generalize (Real.cos μ : ℂ) = cm at *
    generalize (Real.sin μ : ℂ) = sm at *
    generalize (Real.sin ω : ℂ) = sw at *
    generalize (mean k : ℂ) = M at *
    linear_combination (Complex.I * sw ^ 2) * ee - Complex.I * s1 + Complex.I * s2 + (Complex.I * sm ^ 2 * r ^ 2) * i - (Complex.I * cm ^ 2 + Complex.I * sm ^ 2) * rr

/-- Both sectors are taken, in the upper and in the lower wave. -/
theorem amp_both {μ : ℝ} {k : Fin 3 → ℝ} {ω η : ℝ} (hη : η = 1 ∨ η = -1) (hω : Real.cos ω = Real.cos μ * mean k) (hμ : Real.sin μ ≠ 0) : amp μ k ω η 0 ≠ 0 ∧ amp μ k ω η 1 ≠ 0 := by
  have rr := Real.sq_sqrt (room_of k)
  constructor
  · have : z k ≠ 0 := fun h => by
      have a : mean k = 0 := by simpa [z] using congrArg Complex.re h
      have b : Real.sqrt (1 - mean k ^ 2) = 0 := by simpa [z] using congrArg Complex.im h
      rw [a] at b; norm_num at b
    exact mul_ne_zero (by exact_mod_cast hμ) this
  · refine Complex.ofReal_ne_zero.2 fun h => ?_
    have a := Real.sin_sq_add_cos_sq ω
    have b := Real.sin_sq_add_cos_sq μ
    have c : Real.sin ω ^ 2 = (Real.cos μ * Real.sqrt (1 - mean k ^ 2)) ^ 2 := by
      have : Real.cos μ * Real.sqrt (1 - mean k ^ 2) = -(η * Real.sin ω) := by linarith
      rw [this]; rcases hη with rfl | rfl <;> ring
    rw [mul_pow, rr] at c
    rw [hω] at a
    have : Real.sin μ ^ 2 = 0 := by nlinarith
    exact hμ (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! ## Two records -/

/-- **A wave of a step, as a record.** `H` generates the step, `v` turns with the phase `ω`, and `a` are its amplitudes in the two sectors, which turn with the phases `∓ε`. -/
def waveRecord (H : Matrix Sites Sites ℂ) (v : Sites → ℂ) (ω : ℝ) (hv : H *ᵥ v = (ω : ℂ) • v) (pos : 0 < CommonResponse.nsq v) (ε m : ℝ) (hε : ε ≠ 0) (a : Fin 2 → ℂ) (ha : a 0 ≠ 0 ∧ a 1 ≠ 0) (hω : 0 < ω) :
    AdmittedExecution ℝ UnitaryProtocol :=
  ModeRecord.modeRecord H v ω hv pos (MovingRecord.movingProtocol ε m ω hε a ha) 1 (by rwa [mul_one])

theorem waveRecord_lasts (H : Matrix Sites Sites ℂ) (v : Sites → ℂ) (ω : ℝ) (hv pos) (ε m : ℝ) (hε) (a : Fin 2 → ℂ) (ha) (hω : 0 < ω) (hm : m ≠ 0) (hπ : ω ≤ Real.pi) :
    let x := waveRecord H v ω hv pos ε m hε a ha hω
    x.Persists ∧ Capacity x.model ∧ Margin x.model ∧ Map x.model ∧ Protocol x.model ∧ Toll x.model ∧ Governor x.model := by
  have p : (waveRecord H v ω hv pos ε m hε a ha hω).Persists := RestExecution.restExecution_persists _ (MovingRecord.movingProtocol_coherent ε m ω hε a ha hm) _ (by rwa [mul_one]) (by rwa [mul_one])
  exact ⟨p, (waveRecord H v ω hv pos ε m hε a ha hω).six_pillars p⟩

theorem nsq_pos {v : Sites → ℂ} (h : v ≠ 0) : 0 < CommonResponse.nsq v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  rw [ModeRecord.nsq_eq]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨k, Finset.mem_univ _, Complex.normSq_pos.2 hk⟩

/-- **The upper wave and the empty lower place are both records that last**, for each momentum at which the sectors turn. Both take the phase `phase μ k` at each tick, and their updates are the step `U` and the conjugate step. -/
theorem both_last {μ : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) {k : Fin 3 → ℝ} (moves : mean k ^ 2 ≠ 1) :
    ∃ (up low : Sites → ℂ) (x y : AdmittedExecution ℝ UnitaryProtocol) (H G : Matrix Sites Sites ℂ),
      (up ≠ 0 ∧ pair μ k *ᵥ up = Complex.exp (-(Complex.I * phase μ k)) • up) ∧ (low ≠ 0 ∧ pair μ k *ᵥ low = Complex.exp (Complex.I * phase μ k) • low) ∧
      (ModeRecord.modeUpdate H 1 = pair μ k ∧ H *ᵥ up = (phase μ k : ℂ) • up) ∧ (G = -H.map star ∧ G *ᵥ star low = (phase μ k : ℂ) • star low) ∧
      (∃ hv pos ε m hε a ha hω, x = waveRecord H up (phase μ k) hv pos ε m hε a ha hω) ∧ (∃ hv pos ε m hε a ha hω, y = waveRecord G (star low) (phase μ k) hv pos ε m hε a ha hω) ∧
      (x.Persists ∧ Capacity x.model ∧ Margin x.model ∧ Map x.model ∧ Protocol x.model ∧ Toll x.model ∧ Governor x.model) ∧
      (y.Persists ∧ Capacity y.model ∧ Margin y.model ∧ Map y.model ∧ Protocol y.model ∧ Toll y.model ∧ Governor y.model) := by
  obtain ⟨u, u0, hu⟩ := spin_exists k
  have c0 : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have c1 : Real.cos μ < 1 := by rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
  have m := mean_le k
  have hω : Real.cos (phase μ k) = Real.cos μ * mean k := Real.cos_arccos (by nlinarith) (by nlinarith)
  have w0 : 0 < phase μ k := Real.arccos_pos.2 (by nlinarith)
  have w1 : phase μ k < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by rw [h, Real.cos_pi] at hω; nlinarith
  have s0 := Real.sin_pos_of_pos_of_lt_pi w0 w1
  have sm : Real.sin μ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  have dbl : pair μ k + (pair μ k)ᴴ = ((2 * Real.cos (phase μ k) : ℝ) : ℂ) • 1 := by rw [pair_double, hω]
  let w (η : ℝ) : Sites → ℂ := Sum.elim (amp μ k (phase μ k) η 0 • u) (amp μ k (phase μ k) η 1 • u)
  have ne (η : ℝ) (hη : η = 1 ∨ η = -1) : w η ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
    have := congrFun h (Sum.inl i)
    exact mul_ne_zero (amp_both hη hω sm).1 hi this
  have wave (η : ℝ) (hη : η = 1 ∨ η = -1) : pair μ k *ᵥ w η = Complex.exp (-(Complex.I * (η * phase μ k : ℝ))) • w η := amp_wave hη hω hu
  let N := direction (pair μ k) (phase μ k)
  have dw (η : ℝ) (hη : η = 1 ∨ η = -1) : N *ᵥ w η = (η : ℂ) • w η := direction_wave (pair_unitary μ k) s0.ne' hη (wave η hη)
  let H : Matrix Sites Sites ℂ := (phase μ k : ℂ) • N
  have up : H *ᵥ w 1 = (phase μ k : ℂ) • w 1 := by simp only [H, smul_mulVec, dw 1 (.inl rfl)]; simp
  have lo : H *ᵥ w (-1) = (-(phase μ k : ℂ)) • w (-1) := by simp only [H, smul_mulVec, dw (-1) (.inr rfl)]; simp
  have star_lo : (-H.map star) *ᵥ star (w (-1)) = (phase μ k : ℂ) • star (w (-1)) := by
    funext i
    have := congrArg star (congrFun lo i)
    simp only [mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply, smul_eq_mul, star_neg] at this
    have r : star (phase μ k : ℂ) = phase μ k := Complex.conj_ofReal _
    rw [r] at this
    simp only [mulVec, dotProduct, Matrix.neg_apply, map_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, this, neg_neg]
  -- the phase at which the first sector turns by itself
  let θ := Real.arccos (mean k)
  have hθ : θ ≠ 0 := fun h => by
    have : mean k = 1 := le_antisymm m.1 (Real.arccos_eq_zero.1 h)
    exact moves (by rw [this]; norm_num)
  have b1 := amp_both (.inl rfl) hω sm
  have b2 := amp_both (η := -1) (.inr rfl) hω sm
  have b3 : (star (amp μ k (phase μ k) (-1))) 0 ≠ 0 ∧ (star (amp μ k (phase μ k) (-1))) 1 ≠ 0 := ⟨star_ne_zero.2 b2.1, star_ne_zero.2 b2.2⟩
  have q1 := nsq_pos (ne 1 (.inl rfl))
  have q2 := nsq_pos (star_ne_zero.2 (ne (-1) (.inr rfl)))
  refine ⟨w 1, w (-1), waveRecord H (w 1) _ up q1 (-θ) (Real.sin μ) (neg_ne_zero.2 hθ) _ b1 w0, waveRecord (-H.map star) (star (w (-1))) _ star_lo q2 θ (Real.sin μ) hθ _ b3 w0, H, -H.map star,
    ⟨ne 1 (.inl rfl), by simpa using wave 1 (.inl rfl)⟩, ⟨ne (-1) (.inr rfl), by simpa using wave (-1) (.inr rfl)⟩, ⟨step_is_update (pair_unitary μ k) s0.ne' dbl, up⟩, ⟨rfl, star_lo⟩,
    ⟨_, _, _, _, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, rfl⟩, waveRecord_lasts _ _ _ _ _ _ _ _ _ _ _ sm w1.le, waveRecord_lasts _ _ _ _ _ _ _ _ _ _ _ sm w1.le⟩

/-- **A lower wave by itself is no record of the library.** Its bill for each tick would be below zero, and each model asks for a bill that is not. -/
theorem no_lower_record {E P : Type*} [NormedAddCommGroup E] (x : Model E P) {ω : ℝ} (h0 : 0 < ω) : x.demand ≠ -ω := fun h => by linarith [x.demand_nonneg]

/-! ## A carrier goes over -/

/-- The upper waves at rest. -/
def upper : Matrix Sites Sites ℂ := (2 : ℂ)⁻¹ • fromBlocks 1 1 1 1

/-- The lower waves at rest. -/
def lowerPart : Matrix Sites Sites ℂ := (2 : ℂ)⁻¹ • fromBlocks 1 (-1) (-1) 1

/-- These are the two parts of the step at rest, with the phases `∓μ`. -/
theorem rest_parts (μ : ℝ) : pair μ 0 * upper = Complex.exp (-(Complex.I * μ)) • upper ∧ pair μ 0 * lowerPart = Complex.exp (Complex.I * μ) • lowerPart ∧ upper + lowerPart = 1 ∧ upper * lowerPart = 0 := by
  have w0 : walk 0 = 1 := by rw [walk, turn_rest]; simp [mean]; norm_num
  have a : Complex.exp (Complex.I * μ) = Real.cos μ + Complex.I * Real.sin μ := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have b : Complex.exp (-(Complex.I * μ)) = Real.cos μ - Complex.I * Real.sin μ := by
    rw [show -(Complex.I * (μ : ℂ)) = (-(μ : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pair_blocks, w0, b, upper, Matrix.mul_smul, fromBlocks_multiply, smul_comm, fromBlocks_smul (Real.cos μ - Complex.I * Real.sin μ : ℂ)]
    congr 2 <;> simp <;> module
  · rw [pair_blocks, w0, a, lowerPart, Matrix.mul_smul, fromBlocks_multiply, smul_comm, fromBlocks_smul (Real.cos μ + Complex.I * Real.sin μ : ℂ)]
    congr 2 <;> simp <;> module
  · rw [upper, lowerPart, ← smul_add, fromBlocks_add]
    rw [← fromBlocks_one, fromBlocks_smul]; congr 1 <;> simp <;> module
  · rw [upper, lowerPart, smul_mul_smul_comm, fromBlocks_multiply]; simp

/-- What one tick with the phases `θ` on the links takes from the lower waves at rest to the upper ones. -/
theorem moved (μ : ℝ) (θ : Fin 3 → ℝ) : upper * pair μ θ * lowerPart = (Complex.I * Complex.exp (Complex.I * μ) / 2) • fromBlocks (turn θ) (-turn θ) (turn θ) (-turn θ) := by
  have a : Complex.exp (Complex.I * μ) = Real.cos μ + Complex.I * Real.sin μ := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have w' : (walk θ)ᴴ = walk θ - (2 * Complex.I) • turn θ := by rw [walk_adjoint, walk]; module
  rw [pair_blocks, w', a, upper, lowerPart, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul, fromBlocks_smul]
  congr 1 <;> simp <;> module

/-- **One tick takes the share `1 − (mean θ)²` of each lower wave at rest up**, for each mass. -/
theorem goes_up (μ : ℝ) (θ : Fin 3 → ℝ) : (upper * pair μ θ * lowerPart)ᴴ * (upper * pair μ θ * lowerPart) = ((1 - mean θ ^ 2 : ℝ) : ℂ) • lowerPart := by
  have t : (turn θ)ᴴ = turn θ := five_hermitian _ _ _
  have e : star (Complex.I * Complex.exp (Complex.I * μ) / 2) * (Complex.I * Complex.exp (Complex.I * μ) / 2) = 1 / 4 := by
    have : star (Complex.exp (Complex.I * μ)) * Complex.exp (Complex.I * μ) = 1 := by rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat] at this ⊢
    linear_combination (-(Complex.I ^ 2) / 4) * this - Complex.I_sq / 4
  rw [moved, conjTranspose_smul, fromBlocks_conjTranspose, smul_mul_smul_comm, e, fromBlocks_multiply, lowerPart]
  simp only [conjTranspose_neg, t, turn_square, Matrix.neg_mul, Matrix.mul_neg, neg_neg, fromBlocks_smul]
  congr 1 <;> module

/-- **The inverse step takes the same share down.** -/
theorem goes_down (μ : ℝ) (θ : Fin 3 → ℝ) : (lowerPart * (pair μ θ)ᴴ * upper)ᴴ * (lowerPart * (pair μ θ)ᴴ * upper) = ((1 - mean θ ^ 2 : ℝ) : ℂ) • upper := by
  have t : (turn θ)ᴴ = turn θ := five_hermitian _ _ _
  have hu : upperᴴ = upper := by simp [upper, conjTranspose_smul, fromBlocks_conjTranspose]
  have hl : lowerPartᴴ = lowerPart := by simp [lowerPart, conjTranspose_smul, fromBlocks_conjTranspose]
  have f : lowerPart * (pair μ θ)ᴴ * upper = (upper * pair μ θ * lowerPart)ᴴ := by simp only [conjTranspose_mul, hu, hl, Matrix.mul_assoc]
  have e : (Complex.I * Complex.exp (Complex.I * μ) / 2) * star (Complex.I * Complex.exp (Complex.I * μ) / 2) = 1 / 4 := by
    have : star (Complex.exp (Complex.I * μ)) * Complex.exp (Complex.I * μ) = 1 := by rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat] at this ⊢
    linear_combination (-(Complex.I ^ 2) / 4) * this - Complex.I_sq / 4
  rw [f, conjTranspose_conjTranspose, moved, conjTranspose_smul, fromBlocks_conjTranspose, smul_mul_smul_comm, e, fromBlocks_multiply, upper]
  simp only [conjTranspose_neg, t, turn_square, Matrix.neg_mul, Matrix.mul_neg, neg_neg, fromBlocks_smul]
  congr 1 <;> module

/-- **With no phases on the links nothing goes over.** -/
theorem none_without (μ : ℝ) : upper * pair μ 0 * lowerPart = 0 := by rw [moved, turn_rest]; simp

/-- A tick that takes a share up: a quarter turn on each axis takes all of it. -/
theorem all_up (μ : ℝ) : (upper * pair μ (diagonal (Real.pi / 2)) * lowerPart)ᴴ * (upper * pair μ (diagonal (Real.pi / 2)) * lowerPart) = lowerPart := by
  rw [goes_up, mean_diagonal, Real.cos_pi_div_two]; simp

/-! ## The light -/

/-- **One wave of light is not enough**, for each price up to `1/3`. -/
theorem one_not_enough {g : ℝ} (g1 : g ≤ 1 / 3) (μ : ℝ) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) : ω ≤ phase μ k + phase μ (k - K) := by
  have m := mean_le K
  have full := (same_cone K (Real.arccos (mean K))).2 (Real.cos_arccos m.2 m.1)
  have pos : 0 ≤ size K := by unfold size; positivity
  refine le_trans ?_ (one_light μ k K (Real.arccos_nonneg _) (Real.arccos_le_pi _) full)
  have c (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this; nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  refine (Real.strictAntiOn_cos.le_iff_ge ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨w0, w1⟩).1 ?_
  rw [c, c]; nlinarith

/-- **Two waves head on are enough, for each price in the window** `cos² μ / 3 ≤ g`, if `μ ≤ π / 3`. -/
theorem two_enough {g μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 3) (low : Real.cos μ ^ 2 / 3 ≤ g) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ 4 * Real.sin (μ / 2) ^ 2 = g * size (diagonal t) ∧ 4 * Real.sin (μ / 2) ^ 2 = g * size (diagonal (-t)) ∧ diagonal t + diagonal (-t) = 0 ∧ μ + μ = phase μ 0 + phase μ 0 := by
  have pi := Real.pi_pos
  have half : 1 / 2 ≤ Real.cos μ := by rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) low
  have s : 0 < Real.sin (μ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sq : Real.sin (μ / 2) ^ 2 ≤ 3 * g := by
    have := Real.cos_two_mul (μ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    nlinarith [Real.sin_sq_add_cos_sq (μ / 2)]
  let x := Real.sin (μ / 2) / Real.sqrt (3 * g)
  have r0 : 0 < Real.sqrt (3 * g) := Real.sqrt_pos.2 (by linarith)
  have x0 : 0 < x := div_pos s r0
  have x1 : x ≤ 1 := (div_le_one r0).2 (Real.le_sqrt_of_sq_le sq)
  have xx : x ^ 2 * (3 * g) = Real.sin (μ / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith), div_mul_cancel₀ _ (by linarith)]
  have back : Real.sin (2 * Real.arcsin x / 2) = x := by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) x1]
  refine ⟨2 * Real.arcsin x, by linarith [Real.arcsin_pos.2 x0], by linarith [Real.arcsin_le_pi_div_two x], ?_, ?_, ?_, by rw [pair_rest h0.le (by linarith)]⟩
  · simp only [size, LightPrice.diagonal, back, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
  · simp only [size, LightPrice.diagonal, neg_div, Real.sin_neg, neg_sq, back, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
  · funext j; simp [LightPrice.diagonal]

/-! ## The state of the lower waves -/

/-- **The step does not ask for the lower waves to be taken.** For the empty set, the full one and that of the lower waves, the total phase is the same at each tick, since each wave keeps its phase. The least one is chosen by selection. -/
theorem empty_also_stays {ι : Type*} [Fintype ι] (e : ι → ℝ) : ∑ i ∈ (∅ : Finset ι), e i = 0 ∧ ∑ i ∈ lower e, e i ≤ 0 :=
  ⟨Finset.sum_empty, Finset.sum_nonpos fun _ hi => (Finset.mem_filter.1 hi).2.le⟩

end E8Transitions.PairRecords
