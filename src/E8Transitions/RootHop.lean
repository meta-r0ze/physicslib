import E8Transitions.SilentLight
import E8Action.PinAction
import E8Action.LocalUnitary
import E8Action.StateIdentification
import PersistenceMechanics.HeldRecord

/-!
# A silent root as one act: turn and move

`ClockStep`: matter can hop by the twelve silent roots. `SilentLight`: what lasts at short waves depends on `w`, the even term of the hop over the odd one. This module says what gives `w`.

**1. The even term** (`even_forced`). On E8 a root acts by its reflection. Done twice, a reflection does nothing. A root and its opposite have the same reflection. So let the hop by a root and by its opposite be one act that is undone if it is done again. Then **`w` is `1` or `−1`**, and nothing between.
* `reflect_iff`: such an act on places and ways is undone by itself exactly if the turn `S` of the move has `S² = 0`, and `S Sᴴ + Sᴴ S = 1`.
* `link_square`: for the spin matrix of a direction with an even term, `S² = (w² − 1)/4`.
* The sign of `w` is that of the mass, and only the two together are read. Here `w = 1` goes with `m ≥ 0`.

**So E8 is on the side `w = 1` of the table in `SilentLight`:** light holds, and very fast charges give off light until they are slower.

**2. The step** (`matter_step`). The twelve hops at one price `c`, with the mass `m`, and one common tick that stands still. On the addresses of E8 its total is kept, nothing is lost, and the clock goes on by one.

**3. Its waves.** At a momentum the total is `V · α + W β` (`motion`, `lift`).
* `rate_square`: its square is `|V|² + W²`. So each wave has the rate `E` or `−E`, with `E = √(|V|² + W²)`.
* `least`: `E` is at least `m`. So a pair costs at least `2 m` (`pair_least`).
* `wave_held`: **each wave is a held record of the pulse**, the upper ones and the lower ones, if `m > 0` and the rate for each tick is less than `π`. What is held together are the two walls.

**Premise.** A silent root acts on places and ways as one act that undoes itself. This is what a reflection does, and it is a reading of "a root acts by its reflection" for a root that also moves. The mass `m`, the price `c` and the price of light are put in.
-/

noncomputable section
namespace E8Transitions.RootHop
open Matrix E8Action E8Action.ConcreteFermion E8Action.PinAction ClockStep PersistenceMechanics
open PersistenceMechanics.HeldRecord (Held)
open E8Action.ClockAlignment (sliceRoots)

/-! ## 1. The even term -/

section
variable {G W : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype W] [DecidableEq W]

/-- The hop by `d` and by its opposite as one act. -/
def act (d : G) (S : Matrix W W ℂ) : Matrix (G × W) (G × W) ℂ := move d S + move (-d) Sᴴ

/-- **When is the act undone by itself?** -/
theorem reflect_iff {d : G} (h2 : d + d ≠ 0) (h4 : d + d + (d + d) ≠ 0) (S : Matrix W W ℂ) : act d S * act d S = 1 ↔ S * S = 0 ∧ S * Sᴴ + Sᴴ * S = 1 := by
  have e : act d S * act d S = move (d + d) (S * S) + move 0 (S * Sᴴ + Sᴴ * S) + move (-(d + d)) (S * S)ᴴ := by
    have add (x : G) (A B : Matrix W W ℂ) : move x (A + B) = move x A + move x B := by
      ext p q; simp only [move, Matrix.add_apply]; split_ifs <;> simp
    rw [act, add_mul, mul_add, mul_add, move_mul, move_mul, move_mul, move_mul, add_neg_cancel, neg_add_cancel, ← neg_add, add, conjTranspose_mul]
    abel
  have n2 : ¬(0 : G) = d + d := fun h => h2 h.symm
  have n3 : ¬(0 : G) = -(d + d) := fun h => h2 (neg_eq_zero.1 h.symm)
  have n4 : ¬d + d = -(d + d) := fun h => h4 (by nth_rw 1 [h]; exact neg_add_cancel _)
  rw [e]
  constructor
  · intro h
    constructor
    · ext a b
      have := congrFun (congrFun h (d + d, a)) (0, b)
      rw [neg_add] at n4
      simpa [move, h2, n4, Matrix.one_apply] using this
    · ext a b
      have := congrFun (congrFun h (0, a)) (0, b)
      rw [neg_add] at n3
      simpa [move, n2, n3, Matrix.one_apply] using this
  · rintro ⟨a, b⟩
    rw [a, b]
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [move, conjTranspose_zero, Matrix.add_apply, Matrix.zero_apply, ite_self, add_zero, zero_add, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
end

/-- The spin matrix of a direction, with an even term. -/
def link (w : ℝ) (n : Fin 3 → ℝ) : Spin := (Complex.I / 2) • spatial n - (w / 2 : ℂ) • beta

theorem cross (n : Fin 3 → ℝ) : spatial n * beta + beta * spatial n = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, alpha, beta, Fin.sum_univ_three] <;> ring

theorem link_square (w : ℝ) {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) : link w n * link w n = ((w ^ 2 - 1) / 4 : ℂ) • 1 := by
  have a := spatial_square n
  rw [unit, Complex.ofReal_one, one_smul] at a
  have c : beta * spatial n = -(spatial n * beta) := eq_neg_of_add_eq_zero_right (cross n)
  simp only [link, sub_mul, mul_sub, smul_mul_smul_comm, a, beta_square, c]
  have i := Complex.I_mul_I
  match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * i

theorem link_back (w : ℝ) (n : Fin 3 → ℝ) : (link w n)ᴴ = -((Complex.I / 2) • spatial n) - (w / 2 : ℂ) • beta := by
  rw [link, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (spatial_hermitian n).eq, beta_hermitian.eq]
  simp [neg_div]

theorem link_whole {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) : link 1 n * (link 1 n)ᴴ + (link 1 n)ᴴ * link 1 n = 1 := by
  have a := spatial_square n
  rw [unit, Complex.ofReal_one, one_smul] at a
  have c : beta * spatial n = -(spatial n * beta) := eq_neg_of_add_eq_zero_right (cross n)
  rw [link_back, link]
  simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_smul_comm, a, beta_square, c]
  have i := Complex.I_mul_I
  match_scalars <;> first | ring1 | linear_combination (-1 / 2 : ℂ) * i

section
variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- **The even term is as large as the odd one**, if turn and move are one act that undoes itself. And then it is such an act. -/
theorem even_forced {d : G} (h2 : d + d ≠ 0) (h4 : d + d + (d + d) ≠ 0) {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) (w : ℝ) :
    (act d (link w n) * act d (link w n) = 1 → w = 1 ∨ w = -1) ∧ act d (link 1 n) * act d (link 1 n) = 1 := by
  constructor
  · intro h
    have s := ((reflect_iff h2 h4 _).1 h).1
    rw [link_square w unit] at s
    have := congrFun (congrFun s 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at this
    have r : (w ^ 2 - 1) / 4 = 0 := by exact_mod_cast this
    have q : (w - 1) * (w + 1) = 0 := by linarith
    rcases mul_eq_zero.1 q with q | q
    · left; linarith
    · right; linarith
  · refine (reflect_iff h2 h4 _).2 ⟨?_, link_whole unit⟩
    rw [link_square 1 unit]; norm_num
end

/-! ## 2. The step on E8 -/

/-- The direction of a silent root. -/
def way (r : E8Action.ClockRing.V) (j : Fin 3) : ℝ := Space.place r j / (2 * Real.sqrt 2)

theorem way_unit : ∀ r ∈ sliceRoots, ∑ j, way r j ^ 2 = 1 := by
  have h : ∀ r ∈ sliceRoots, ∑ j, Space.place r j ^ 2 = 8 := by decide +kernel
  intro r hr
  have := h r hr
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [way, div_pow, mul_pow, s, ← Finset.sum_div]
  rw [show (∑ j, (Space.place r j : ℝ) ^ 2) = 8 by exact_mod_cast this]; norm_num

theorem way_neg : ∀ r ∈ sliceRoots, way (-r) = -way r := by
  have h : ∀ r ∈ sliceRoots, ∀ j, Space.place (-r) j = -Space.place r j := by decide +kernel
  intro r hr; funext j
  simp [way, h r hr j, neg_div]

/-- What a move does to the spin: the twelve hops at the price `c`, and the mass at a place. -/
def turn (c m : ℝ) (d : Address) : Spin :=
  if d = 0 then ((c * (m + 12) : ℝ) : ℂ) • beta else ∑ r ∈ sliceRoots.toFinset with cut r = d, ((2 * c : ℝ) : ℂ) • link 1 (way r)

theorem cut_neg (r : E8Action.ClockRing.V) : cut (-r) = -cut r := by funext i; simp [cut]

theorem turn_back (c m : ℝ) (d : Address) : (turn c m d)ᴴ = turn c m (-d) := by
  unfold turn
  by_cases h : d = 0
  · simp only [h, neg_zero, ite_true, conjTranspose_smul, beta_hermitian.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.2 h), conjTranspose_sum]
    have b {x : Address} : ∀ r ∈ sliceRoots.toFinset.filter (fun r => cut r = x), -r ∈ sliceRoots.toFinset.filter (fun r => cut r = -x) := fun r hr => by
      obtain ⟨p, q⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (silent_moves.2 r (List.mem_toFinset.1 p)).2.2.2.2, by rw [cut_neg, q]⟩
    refine Finset.sum_nbij' (fun r => -r) (fun r => -r) b (fun r hr => by simpa using b r hr) (by simp) (by simp) fun r hr => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, way_neg r (List.mem_toFinset.1 (Finset.mem_filter.1 hr).1), link_back, link]
    congr 2
    rw [← smul_neg]; congr 1
    simp [spatial, Finset.sum_neg_distrib]

/-- **The step of matter on E8 with a kept bill**: one common tick that stands still, and the twelve silent hops with the mass as one pulse. -/
theorem matter_step (c m : ℝ) (w : ℂ) (hw : w ^ 43 = 1) :
    let H := ∑ d ∈ insert 0 silent, move d (turn c m d); let U := ticked (move (cut RestTicks.stillTick) 1) H
    H * U = U * H ∧ Uᴴ * U = 1 ∧ reading (phase w) * U = w • (U * reading (phase w)) := by
  have z (d : Address) (h : d ∈ insert 0 silent) : clock d = 0 := by
    rcases Finset.mem_insert.1 h with rfl | h
    · simp [clock]
    · exact silent_clock h
  refine on_addresses (fun x => by rw [phase_add hw, clock_is.1, show (1 : ZMod 43).val = 1 from rfl, pow_one]) (fun d hd x => by rw [phase_add hw, z d hd, ZMod.val_zero, pow_zero, one_mul]) (fun d hd => ?_) fun d _ => turn_back c m d
  rcases Finset.mem_insert.1 hd with rfl | h
  · simp
  · exact Finset.mem_insert_of_mem (silent_back d h)

/-! ## 3. Its waves -/

/-- The odd part at the momentum `k`, for the price `c`. -/
def motion (c : ℝ) (k : Fin 3 → ℝ) (j : Fin 3) : ℝ := c * ∑ a, 2 * Real.sin (∑ i, k i * SilentLight.six a i) * (SilentLight.six a j / Real.sqrt 2)

/-- The even part. -/
def lift (c m : ℝ) (k : Fin 3 → ℝ) : ℝ := c * (m + ∑ a, 2 * (1 - Real.cos (∑ i, k i * SilentLight.six a i)))

/-- The total at a momentum. -/
def total (V : Fin 3 → ℝ) (L : ℝ) : Spin := spatial V + (L : ℂ) • beta

def rate (V : Fin 3 → ℝ) (L : ℝ) : ℝ := Real.sqrt (∑ j, V j ^ 2 + L ^ 2)

theorem rate_square (V : Fin 3 → ℝ) (L : ℝ) : total V L * total V L = ((rate V L ^ 2 : ℝ) : ℂ) • 1 := by
  have c : beta * spatial V = -(spatial V * beta) := eq_neg_of_add_eq_zero_right (cross V)
  rw [rate, Real.sq_sqrt (by positivity)]
  simp only [total, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, spatial_square, beta_square, c]
  match_scalars <;> ring

/-- **The lift is at least the mass.** -/
theorem lift_least {c m : ℝ} (hc : 0 ≤ c) (k : Fin 3 → ℝ) : c * m ≤ lift c m k := by
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => ?_)) hc
  linarith [Real.cos_le_one (∑ i, k i * SilentLight.six a i)]

/-- **No wave has a smaller rate than the mass.** -/
theorem least {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (k : Fin 3 → ℝ) : c * m ≤ rate (motion c k) (lift c m k) := by
  refine Real.le_sqrt_of_sq_le ?_
  have a := pow_le_pow_left₀ (mul_nonneg hc hm) (lift_least (m := m) hc k) 2
  have b : 0 ≤ ∑ j, motion c k j ^ 2 := by positivity
  linarith

/-- **A pair costs two masses at least**, and two at rest cost just that. -/
theorem pair_least {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) : (∀ k k', 2 * (c * m) ≤ rate (motion c k) (lift c m k) + rate (motion c k') (lift c m k')) ∧ rate (motion c 0) (lift c m 0) = c * m := by
  refine ⟨fun k k' => by linarith [least hc hm k, least hc hm k'], ?_⟩
  have a : motion c 0 = 0 := by funext j; simp [motion]
  have b : lift c m 0 = c * m := by simp [lift]
  rw [a, b, rate]; simp [Real.sqrt_sq (mul_nonneg hc hm)]

/-- The first wall. -/
def wall (i : Fin 4) : Bool := decide (i < 2)

/-- **Each wave is a held record of the pulse.** `η` is `1` for an upper wave and `−1` for a lower one. -/
theorem wave_held (V : Fin 3 → ℝ) {L : ℝ} (hL : 0 < L) (small : rate V L < Real.pi) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ ψ, total V L *ᵥ ψ = ((η * rate V L : ℝ) : ℂ) • ψ ∧ Held (OnePulse.pulse (total V L)) (Complex.exp (-(Complex.I * (η * rate V L : ℝ)))) ψ wall := by
  have pos : 0 < rate V L := Real.sqrt_pos.2 (by positivity)
  obtain ⟨E, hE⟩ : ∃ E, E = rate V L := ⟨_, rfl⟩
  have sq := rate_square V L
  rw [← hE] at pos small sq ⊢
  have ne : (E : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have ηη : (η : ℂ) * η = 1 := by rcases hη with h | h <;> simp [h]
  have η0 : (η : ℂ) ≠ 0 := fun h => by simp [h] at ηη
  have sin0 : (Real.sin E : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi pos small).ne'
  -- the pulse of an operator with one squared rate
  let N : Spin := (E : ℂ)⁻¹ • total V L
  have NN : N * N = 1 := by
    simp only [N, smul_mul_smul_comm, sq, smul_smul]
    rw [show (E : ℂ)⁻¹ * (E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ) = 1 by push_cast; field_simp, one_smul]
  have pul : OnePulse.pulse (total V L) = (Real.cos E : ℂ) • 1 - (Complex.I * Real.sin E) • N := by
    have q : (-Complex.I) • total V L = (Complex.I * ((-E : ℝ) : ℂ)) • N := by
      simp only [N, smul_smul]; congr 1; push_cast; field_simp
    rw [OnePulse.pulse, q, E8Action.NativeObservation.exp_involution N NN, LocalUnitary.rotation]
    simp [sub_eq_add_neg]
  let e : Fin 4 → ℂ := Pi.single 0 1
  let ψ := ((E : ℂ) • (1 : Spin) + (η : ℂ) • total V L) *ᵥ e
  have eig : total V L *ᵥ ψ = ((η * E : ℝ) : ℂ) • ψ := by
    simp only [ψ, mulVec_mulVec, mul_add, mul_smul_comm, mul_one, sq, ← smul_mulVec]
    congr 1
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    push_cast
    rw [show (η : ℂ) * E * η = E by linear_combination (E : ℂ) * ηη]
    match_scalars <;> ring
  -- the lower wall of `total` on a vector of the upper wall is the lift
  have low (v : Fin 4 → ℂ) (h2 : v 2 = 0) (h3 : v 3 = 0) : (total V L *ᵥ v) 2 = L * v 0 ∧ (total V L *ᵥ v) 3 = L * v 1 := by
    constructor <;> simp [total, spatial, alpha, beta, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, h2, h3]
  have up (v : Fin 4 → ℂ) (h0 : v 0 = 0) (h1 : v 1 = 0) : (total V L *ᵥ v) 0 = L * v 2 ∧ (total V L *ᵥ v) 1 = L * v 3 := by
    constructor <;> simp [total, spatial, alpha, beta, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, h0, h1]
  have l0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have there : ψ ≠ 0 := fun h => by
    have a := (low e (by simp [e]) (by simp [e])).1
    have b := congrFun h 2
    simp only [ψ, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, Pi.zero_apply] at b
    simp [e, η0, l0] at b
  have wave (v : Fin 4 → ℂ) : OnePulse.pulse (total V L) *ᵥ v = Complex.exp (-(Complex.I * (η * E : ℝ))) • v ↔ total V L *ᵥ v = ((η * E : ℝ) : ℂ) • v := by
    have x : Complex.exp (-(Complex.I * (η * E : ℝ))) = Real.cos E - Complex.I * Real.sin E * η := by
      rw [show -(Complex.I * ((η * E : ℝ) : ℂ)) = ((-(η * E) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      rcases hη with h | h <;> simp [h] <;> ring
    have is : Complex.I * Real.sin E ≠ 0 := mul_ne_zero Complex.I_ne_zero sin0
    rw [pul, x, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sub_smul, sub_right_inj, mul_smul (Complex.I * (Real.sin E : ℂ)) (η : ℂ) v, smul_right_inj is, smul_mulVec]
    constructor
    · intro h
      have := congrArg (fun v => (E : ℂ) • v) h
      simp only [smul_smul, mul_inv_cancel₀ ne, one_smul] at this
      rw [this]; congr 1; push_cast; ring
    · intro h
      rw [h, smul_smul]; congr 1; push_cast; field_simp
  refine ⟨ψ, eig, there, (wave ψ).2 eig, fun h => ?_⟩
  have c := (wave _).1 h
  obtain ⟨a, b⟩ := low (HeldRecord.cut wall ψ) (by simp [HeldRecord.cut, wall]) (by simp [HeldRecord.cut, wall])
  rw [c] at a b
  have p0 : ψ 0 = 0 := by simpa [HeldRecord.cut, wall, l0] using a
  have p1 : ψ 1 = 0 := by simpa [HeldRecord.cut, wall, l0] using b
  obtain ⟨a, b⟩ := up ψ p0 p1
  rw [eig] at a b
  have p2 : ψ 2 = 0 := by simpa [p0, l0] using a
  have p3 : ψ 3 = 0 := by simpa [p1, l0] using b
  exact there (by funext i; fin_cases i <;> assumption)

/-- **On the silent hops**: each wave of matter with a mass is a held record, as long as its rate for each tick is less than `π`. -/
theorem matter_held {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (k : Fin 3 → ℝ) (small : rate (motion c k) (lift c m k) < Real.pi) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ ψ, Held (OnePulse.pulse (total (motion c k) (lift c m k))) (Complex.exp (-(Complex.I * (η * rate (motion c k) (lift c m k) : ℝ)))) ψ wall :=
  let ⟨ψ, _, h⟩ := wave_held (motion c k) (lt_of_lt_of_le (mul_pos hc hm) (lift_least hc.le k)) small hη
  ⟨ψ, h⟩

end E8Transitions.RootHop
