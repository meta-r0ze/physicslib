import ParticleSubstrate.RelativeClock
import PersistenceMechanics.CapacityPartitioning

/-!
# The parts of the light and heavy clock

**Parts that have a place** must keep near each other.
* `near_forces_speed`: two free parts with constant speeds stay within a bound only if the speeds are equal.
* `common_range`: on the two-wall energy the light and the heavy part have a common speed exactly up to `√(1 + M²) − M`, the limit of the heavy one. `two_momenta`: below its limit each part has two values of `sin² κ` for a speed.
* `long_wave_clock`: for long waves their phase, read at the place they share, turns at `√(1 − v²)`. On the lattice it is `RecordWays.own_split` of the one less that of the other.

**Parts of one momentum** have no place, and their phase is the same everywhere (`RelativeClock.same_everywhere`).
* `common_momentum`: near rest the difference of the energies is `1 − p²/(2 g (g + 1))`, on the root walk too. The change of the detuning with the momentum drops out. So at one momentum the walk and the two-wall record give one clock
  near rest. At one speed they do not: there the detuning stays (`ClockParts` numbers in the OVERVIEW).

So common speed and common momentum are two clocks. PM asks for a common speed only of parts that have a place.

**The reading.**
* `no_passive_beat`: a reading that leaves the energy alone sees no phase between two energies. So **no passive reading of this clock exists**.
* `wall_disturbs`: the weight of a wall is a reading that does see it, and it does not leave the energy alone. Each registration changes the state.

**Narrowest open operation.** After each reading, something has to restore the pair with its phase. The reference in the repo restores a known state, and this phase is not known to it. No operation here does it.
-/

noncomputable section
open Matrix Filter Topology
namespace ParticleSubstrate.ClockParts
open E8Action E8Action.Execution.MovingRecord E8Action.ConcreteFermion RecordMotion RelativeClock

/-! ## Parts with a place -/

/-- **Bounded distance forces one speed.** -/
theorem near_forces_speed (x y v w B : ℝ) (h : ∀ n : ℕ, |(x + n * v) - (y + n * w)| ≤ B) : v = w := by
  have := PersistenceMechanics.CapacityPartitioning.bounded_backlog_zero_drift (x - y) (v - w) B fun n => by
    have := h n
    rwa [show x + n * v - (y + n * w) = x - y + n * (v - w) by ring] at this
  linarith

/-- The limit of the speed falls with the mass. -/
theorem limit_falls {m M : ℝ} (hm : 0 < m) (h : m ≤ M) : √(1 + M ^ 2) - M ≤ √(1 + m ^ 2) - m := by
  have a := Real.sq_sqrt (by positivity : 0 ≤ 1 + m ^ 2)
  have b := Real.sq_sqrt (by positivity : 0 ≤ 1 + M ^ 2)
  have a0 : m < √(1 + m ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have b0 : M < √(1 + M ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  by_contra c
  rw [not_le] at c
  nlinarith

/-- **The common speeds.** -/
theorem common_range {m M v : ℝ} (hm : 0 < m) (h : m ≤ M) : (∃ κ κ', speed κ m = v ∧ speed κ' M = v) ↔ |v| ≤ √(1 + M ^ 2) - M := by
  constructor
  · rintro ⟨-, κ', -, e⟩
    rw [← e]; exact speed_le κ' (hm.trans_le h)
  · intro b
    obtain ⟨κ, hκ⟩ := speeds_reached hm (b.trans (limit_falls hm h))
    obtain ⟨κ', hκ'⟩ := speeds_reached (hm.trans_le h) b
    exact ⟨κ, κ', hκ, hκ'⟩

/-- **Two values of `sin² κ` for a speed**, the roots of one equation. -/
theorem two_momenta (κ : ℝ) {m : ℝ} (hm : m ≠ 0) :
    (Real.sin κ ^ 2) ^ 2 - (1 - speed κ m ^ 2) * Real.sin κ ^ 2 + speed κ m ^ 2 * m ^ 2 = 0 := by
  have e := energy_pos κ hm
  have q := energy_sq κ m
  have s : speed κ m ^ 2 * (Real.sin κ ^ 2 + m ^ 2) = Real.sin κ ^ 2 * (1 - Real.sin κ ^ 2) := by
    rw [← q, ← mul_pow, speed, div_mul_cancel₀ _ e.ne', mul_pow, Real.cos_sq']
  linear_combination s

/-- **For long waves the clock is `√(1 − v²)`**, since the gaps differ by one. -/
theorem long_wave_clock (p p' v : ℝ) {g : ℝ} (hg : 0 < g) (h : E8Transitions.Redshift.speed p (g + 1) = v) (h' : E8Transitions.Redshift.speed p' g = v) :
    E8Transitions.Redshift.ownRate p (g + 1) - E8Transitions.Redshift.ownRate p' g = √(1 - v ^ 2) := by
  rw [common_speed p p' v (by linarith) hg h h']; ring

/-! ## Parts of one momentum -/

/-- **The change of the detuning drops out.** `u = 1 − cos t`, which is `p²/2` near rest. `c` is the speed of the massless state and `b` the slope of the detuning. For every `b` the difference of the energies starts as
`1 − c² u/(g (g + 1))`. -/
theorem common_momentum (c b δ : ℝ) (h : 0 < DetuningGap.lightGap δ) :
    HasDerivAt (fun u => √(c ^ 2 * (u * (2 - u)) + (DetuningGap.lightGap (δ - b * u) + 1) ^ 2) - √(c ^ 2 * (u * (2 - u)) + DetuningGap.lightGap (δ - b * u) ^ 2))
      (-(c ^ 2 / (DetuningGap.lightGap δ * (DetuningGap.lightGap δ + 1)))) 0 := by
  set g := DetuningGap.lightGap δ
  set s := δ / √(δ ^ 2 + 1 / 4)
  have G : HasDerivAt (fun u => DetuningGap.lightGap (δ - b * u)) (s * (-b)) 0 := by
    have i : HasDerivAt (fun u : ℝ => δ - b * u) (-b) 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_sub δ
    have o : HasDerivAt DetuningGap.lightGap s (δ - b * 0) := by rw [mul_zero, sub_zero]; exact gap_deriv δ
    exact HasDerivAt.comp (0 : ℝ) (h₂ := DetuningGap.lightGap) o i
  have K : HasDerivAt (fun u : ℝ => c ^ 2 * (u * (2 - u))) (c ^ 2 * 2) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).fun_mul ((hasDerivAt_id' (0 : ℝ)).const_sub 2)).const_mul (c ^ 2))
    simpa using this
  have z : DetuningGap.lightGap (δ - b * 0) = g := by simp [g]
  have H := (K.fun_add ((G.add_const 1).fun_pow 2)).sqrt (by simp only [z]; positivity)
  have L := (K.fun_add (G.fun_pow 2)).sqrt (by simp only [z]; positivity)
  refine (H.fun_sub L).congr_deriv ?_
  simp only [z]
  have e1 : √(c ^ 2 * (0 * (2 - 0)) + (g + 1) ^ 2) = g + 1 := by simpa using Real.sqrt_sq (by linarith : 0 ≤ g + 1)
  have e2 : √(c ^ 2 * (0 * (2 - 0)) + g ^ 2) = g := by simpa using Real.sqrt_sq h.le
  rw [e1, e2]
  have : g + 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-! ## The reading -/

/-- **No passive reading sees the beat.** `A` leaves the energy alone, and the two states have two energies. -/
theorem no_passive_beat {n : Type*} [Fintype n] (H A : Matrix n n ℂ) (hH : H.IsHermitian) (hA : H * A = A * H) {v w : n → ℂ} {E E' : ℝ}
    (hv : H *ᵥ v = (E : ℂ) • v) (hw : H *ᵥ w = (E' : ℂ) • w) (ne : E ≠ E') : star v ⬝ᵥ A *ᵥ w = 0 := by
  have a : star v ⬝ᵥ H *ᵥ (A *ᵥ w) = (E' : ℂ) * (star v ⬝ᵥ A *ᵥ w) := by
    rw [mulVec_mulVec, hA, ← mulVec_mulVec, hw, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have b : star v ⬝ᵥ H *ᵥ (A *ᵥ w) = (E : ℂ) * (star v ⬝ᵥ A *ᵥ w) := by
    rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec, hv, star_smul, smul_dotProduct, smul_eq_mul]
    simp
  have c : ((E : ℂ) - E') * (star v ⬝ᵥ A *ᵥ w) = 0 := by linear_combination a - b
  rcases mul_eq_zero.1 c with c | c
  · exact absurd (by exact_mod_cast sub_eq_zero.1 c) ne
  · exact c

/-- **The reading of a wall is not passive**, at every momentum and detuning. -/
theorem wall_disturbs (K : Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ) :
    DomainWallSpectrum.H K beta gamma δ * wall ≠ wall * DomainWallSpectrum.H K beta gamma δ := by
  intro h
  have := congrFun (congrFun h (Sum.inl 2)) (Sum.inr 0)
  simp [wall, DomainWallSpectrum.H, DomainWallSpectrum.hop, DomainWallSpectrum.plus, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.vecMul, dotProduct, Matrix.add_apply] at this
  norm_num at this

end ParticleSubstrate.ClockParts
