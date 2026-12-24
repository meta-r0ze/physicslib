import E8Action.ForwardStep

/-!
# Can a tick that stays give the mass?

`ForwardStep.pair` puts an exchange of two sectors by hand on the place, and then hops. Here the exchange is a tick itself: in one tick a node hops and keeps its sector, or it stays and changes its sector.

**Answer.** Unitarity allows it only if the way out and back over two stays ends at the same address as two opposite hops (`addressed_iff`). On E8 it does not: `ParticleSubstrate.ForwardTicks.only_hops_return`. So **if the internal address is kept, a stay cannot
give the mass.** The exchange of `pair` goes with a hop, so all its paths have the same address, and it is not excluded. The rest of this file is the step without the address.

**What unitarity gives** (`mirror_forced`). Let the hops of the first sector be `P(k)`, those of the second `Q(k)`, and let the stays be constant matrices `S` and `T`. Let `Tᴴ T` have the symmetry of space. Then `Tᴴ T = c`, `Pᴴ P = 1 − c` and `c Q = −T Pᴴ S`.
**So a stay takes every state with the same share, and the second sector must be the mirror of the first.** Its step is the adjoint step, up to the two constant frames. The mirror is not an extra choice.

**The step** (`stay`). In the frames in which `S = T` is a number:
* `stay_unitary`, `stay_wave`: exactly unitary, with the wave of `ForwardStep.pair_wave`: `cos ω = cos μ · mean`. So the mass is the same and the curvature is positive.
* `stay_share`: the share of the stay in one tick is `sin² μ`, for each state. The rest phase is `μ`. So the mass says how often a node stays.
* `stay_twin`: the wave with `π` in time and in each direction is the same state with the other sign on the second sector. The second sector has an odd number of stays, so it is on the other sheet. So a sheet has one species, also with a mass.
* `one_sector_no_stay`: in one sector alone a stay is not possible beside the hops, for a step with the symmetry of space that is not only a stay.

**The wall hop of the root walk is not this stay.** `wall_hop_half`: it takes only one half of the states. A symmetric stay takes all with one share.

**What is left, without the address.** The share `sin² μ`. One relative phase of the two sectors, which is zero if inversion of space exchanges them (`stay_parity`).
-/

noncomputable section
open Matrix
namespace E8Action.StayStep
open ConcreteFermion OneHop ForwardStep

/-- **The second sector is the mirror.** -/
theorem mirror_forced (P Q : (Fin 3 → ℝ) → Spin) (S T : Spin) (h : ∀ k, (fromBlocks (P k) S T (Q k))ᴴ * fromBlocks (P k) S T (Q k) = 1)
    (h01 : mirror₀₁ * (Tᴴ * T) = Tᴴ * T * mirror₀₁) (h12 : mirror₁₂ * (Tᴴ * T) = Tᴴ * T * mirror₁₂) (f01 : flip₀₁ * (Tᴴ * T) = Tᴴ * T * flip₀₁) (f12 : flip₁₂ * (Tᴴ * T) = Tᴴ * T * flip₁₂) :
    ∃ c : ℂ, Tᴴ * T = c • 1 ∧ (∀ k, (P k)ᴴ * P k = (1 - c) • 1) ∧ ∀ k, c • Q k = -(T * (P k)ᴴ * S) := by
  obtain ⟨c, hc⟩ := coin_trivial _ h01 h12 f01 f12
  have b (k) := h k
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at b
  refine ⟨c, hc, fun k => ?_, fun k => ?_⟩
  · have := (b k).1
    rw [hc] at this
    rw [sub_smul, one_smul]; exact eq_sub_of_add_eq this
  · have e := (b k).2.1
    have t : T * Tᴴ = c • 1 := by
      by_cases z : c = 0
      · rw [z, zero_smul] at hc ⊢
        have t0 : T = 0 := by
          ext i j
          have e := congrFun (congrFun hc j) j
          simp only [mul_apply, conjTranspose_apply, Matrix.zero_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self] at e
          have e' : ∑ x, Complex.normSq (T x j) = 0 := by exact_mod_cast e
          exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).1 e' i (Finset.mem_univ i))
        rw [t0, zero_mul]
      · have : (c⁻¹ • Tᴴ) * T = 1 := by rw [smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ z, one_smul]
        have r := mul_eq_one_comm.1 this
        rw [mul_smul_comm] at r
        rw [← r, smul_smul, mul_inv_cancel₀ z, one_smul]
    have m := congrArg (T * ·) e
    simp only [mul_add, mul_zero, ← mul_assoc, t, smul_mul_assoc, one_mul] at m
    exact eq_neg_of_add_eq_zero_right m

/-- **The wall hop takes one half of the states.** -/
theorem wall_hop_half : ¬ ∃ c : ℂ, (DomainWallSpectrum.hop beta gamma)ᴴ * DomainWallSpectrum.hop beta gamma = c • 1 := by
  rintro ⟨c, h⟩
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 2) 2
  simp [DomainWallSpectrum.hop, DomainWallSpectrum.plus, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, conjTranspose_apply] at a b
  rw [← b] at a
  norm_num at a

/-- A tick: hop and keep the sector, or stay and change it. -/
def stay (μ : ℝ) (k : Fin 3 → ℝ) : Matrix Sites Sites ℂ :=
  fromBlocks ((Real.cos μ : ℂ) • walk k) ((-Complex.I * Real.sin μ) • 1) ((-Complex.I * Real.sin μ) • 1) ((Real.cos μ : ℂ) • (walk k)ᴴ)

/-- **Exactly unitary.** -/
theorem stay_unitary (μ : ℝ) (k : Fin 3 → ℝ) : (stay μ k)ᴴ * stay μ k = 1 := by
  have p : (Real.cos μ : ℂ) * Real.cos μ + Real.sin μ * Real.sin μ = 1 := by exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq μ] : Real.cos μ * Real.cos μ + Real.sin μ * Real.sin μ = 1)
  have q : Complex.I * (Real.sin μ : ℂ) * (-Complex.I * Real.sin μ) = Real.sin μ * Real.sin μ := by linear_combination (-(Real.sin μ : ℂ) * Real.sin μ) * Complex.I_mul_I
  rw [stay, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, smul_mul_smul_comm, mul_one, one_mul, walk_unitary, walk_unitary', RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, q]
  congr 1
  · rw [← add_smul, p, one_smul]
  · module
  · module
  · rw [← add_smul, add_comm, p, one_smul]

theorem stay_double (μ : ℝ) (k : Fin 3 → ℝ) : stay μ k + (stay μ k)ᴴ = ((2 * (Real.cos μ * mean k) : ℝ) : ℂ) • 1 := by
  have d := walk_double k
  rw [stay, fromBlocks_conjTranspose, fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
  simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, smul_zero]
  congr 1
  · rw [← smul_add, d, smul_smul]; congr 1; push_cast; ring
  · module
  · module
  · rw [← smul_add, add_comm, d, smul_smul]; congr 1; push_cast; ring

/-- **The wave.** -/
theorem stay_wave (μ : ℝ) (k : Fin 3 → ℝ) {v : Sites → ℂ} (hv : v ≠ 0) {ω : ℝ} (e : stay μ k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : Real.cos ω = Real.cos μ * mean k :=
  phase_of (stay_unitary μ k) (stay_double μ k) hv e

/-- **The share of the stay.** -/
theorem stay_share (μ : ℝ) : ((-Complex.I * Real.sin μ) • (1 : Spin))ᴴ * ((-Complex.I * Real.sin μ) • 1) = ((Real.sin μ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one]
  congr 1
  simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination (-(Complex.sin (μ : ℂ)) ^ 2) * Complex.I_mul_I

/-- The parity of the number of stays. -/
def sector : Matrix Sites Sites ℂ := fromBlocks 1 0 0 (-1)

theorem walk_far (k : Fin 3 → ℝ) : walk (fun j => k j + Real.pi) = -walk k := by
  have a : mean (fun j => k j + Real.pi) = -mean k := by simp [mean, Real.cos_add_pi]; ring
  have b : turn (fun j => k j + Real.pi) = -turn k := by
    have t : tilt (fun j => k j + Real.pi) = -tilt k := by simp [tilt, Real.cos_add_pi]; ring
    have t' : tilt' (fun j => k j + Real.pi) = -tilt' k := by simp [tilt', Real.cos_add_pi]; ring
    rw [turn, turn, t, t']
    ext x y
    fin_cases x <;> fin_cases y <;> simp [five, Real.sin_add_pi, neg_div] <;> ring
  rw [walk, walk, a, b]; push_cast; module

/-- **The far corner is the same state**, with the other sign after an odd number of stays. -/
theorem stay_twin (μ : ℝ) (k : Fin 3 → ℝ) : stay μ (fun j => k j + Real.pi) = -(sector * stay μ k * sector) := by
  simp only [stay, sector, walk_far, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> simp

/-- **Inversion of space** exchanges the sectors. -/
theorem stay_parity (μ : ℝ) (k : Fin 3 → ℝ) : swap * stay μ k = stay μ (-k) * swap := by
  have a := gamma_walk k
  have b : gamma * walk k = (walk (-k))ᴴ * gamma := by
    have := congrArg conjTranspose a
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, gamma_hermitian.eq] at this
    calc gamma * walk k = gamma * (walk k * gamma) * gamma := by rw [mul_assoc, mul_assoc, gamma_square, mul_one]
      _ = _ := by rw [this, ← mul_assoc, gamma_square, one_mul]
  simp [swap, stay, fromBlocks_multiply, a, b]

/-- **One sector alone cannot hop and stay.** `B` is the stay. The hops are those of `walk`, with any weight and any phase `r`. -/
theorem one_sector_no_stay (r b : ℂ) (hr : r ≠ 0) (h : ∀ k, (r • walk k + b • 1)ᴴ * (r • walk k + b • 1) = 1) : b = 0 := by
  have w0 : walk 0 = 1 := by
    have : turn 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turn, five, tilt, tilt'] <;> norm_num
    rw [walk, this]; simp [mean]; try norm_num
  have w1 : walk (fun _ => Real.pi) = -1 := by have := walk_far 0; simpa [w0] using this
  have w2 := h (fun _ => Real.pi / 2)
  have m : mean (fun _ => Real.pi / 2) = 0 := by simp [mean]
  have a := congrFun (congrFun (h 0) 0) 0
  have c := congrFun (congrFun (h fun _ => Real.pi) 0) 0
  have t : turn (fun _ => Real.pi / 2) = five (fun _ => 1 / √3) 0 0 := by simp [turn, tilt, tilt']
  rw [walk, m, t] at w2
  have e := congrFun (congrFun w2 0) 1
  rw [w0] at a
  rw [w1] at c
  simp [Matrix.mul_apply, Fin.sum_univ_four] at a c
  simp [five, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] at e
  have s0 : ((√3 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by positivity : √3 ≠ 0))
  have n : Complex.I * ((√3 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero s0) (fun h => by simpa using congrArg Complex.im h)
  have x : (starRingEnd ℂ) b * r - (starRingEnd ℂ) r * b = 0 := (mul_eq_zero.1 (by linear_combination e : Complex.I * ((√3 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) * ((starRingEnd ℂ) b * r - (starRingEnd ℂ) r * b) = 0)).resolve_left n
  have y : (starRingEnd ℂ) r * b = 0 := by linear_combination (a - c) / 4 - x / 2
  exact (mul_eq_zero.1 y).resolve_left ((map_ne_zero _).2 hr)

/-- The step when each part moves an address. The numbers are the phases of a wave in the address: `p` and `q` for the hops of the two sectors, `a` and `b` for the stays. -/
def addressed (p q a b : ℂ) (μ : ℝ) (k : Fin 3 → ℝ) : Matrix Sites Sites ℂ :=
  fromBlocks ((p * Real.cos μ) • walk k) ((a * (-Complex.I * Real.sin μ)) • 1) ((b * (-Complex.I * Real.sin μ)) • 1) ((q * Real.cos μ) • (walk k)ᴴ)

/-- **Two stays and two hops must have the same address.** -/
theorem addressed_iff {p q a b : ℂ} (hp : star p * p = 1) (hq : star q * q = 1) (ha : star a * a = 1) (hb : star b * b = 1) {μ : ℝ} (hc : Real.cos μ ≠ 0) (hs : Real.sin μ ≠ 0) :
    (∀ k, (addressed p q a b μ k)ᴴ * addressed p q a b μ k = 1) ↔ a * b = p * q := by
  have t : (Real.cos μ : ℂ) * Real.cos μ + Real.sin μ * Real.sin μ = 1 := by exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq μ] : Real.cos μ * Real.cos μ + Real.sin μ * Real.sin μ = 1)
  have i2 := Complex.I_mul_I
  have e (k) : (addressed p q a b μ k)ᴴ * addressed p q a b μ k = fromBlocks 1 ((-Complex.I * Real.cos μ * Real.sin μ * (star p * a - star b * q)) • (walk k)ᴴ) ((Complex.I * Real.cos μ * Real.sin μ * (star a * p - star q * b)) • walk k) 1 := by
    rw [addressed, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, smul_mul_smul_comm, mul_one, one_mul, walk_unitary, walk_unitary', star_mul', ← add_smul]
    simp only [RCLike.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg] at hp hq ha hb ⊢
    congr 1
    · rw [show (1 : Spin) = (1 : ℂ) • 1 by rw [one_smul]]
      simp only [smul_smul, mul_one]
      congr 1
      linear_combination ((Real.cos μ : ℂ) * Real.cos μ) * hp + ((Real.sin μ : ℂ) * Real.sin μ) * hb + t - ((starRingEnd ℂ) b * b * Real.sin μ * Real.sin μ) * i2
    · congr 1; ring
    · congr 1; ring
    · rw [show (1 : Spin) = (1 : ℂ) • 1 by rw [one_smul]]
      simp only [smul_smul, mul_one]
      congr 1
      linear_combination ((Real.cos μ : ℂ) * Real.cos μ) * hq + ((Real.sin μ : ℂ) * Real.sin μ) * ha + t - ((starRingEnd ℂ) a * a * Real.sin μ * Real.sin μ) * i2
  constructor
  · intro h
    have g := h 0
    rw [e, ← fromBlocks_one, fromBlocks_inj] at g
    have z := g.2.1
    have w : walk 0 * (walk 0)ᴴ = 1 := walk_unitary' 0
    have z' := congrArg (walk 0 * ·) z
    simp only [mul_smul_comm, w, mul_zero] at z'
    have z'' := (smul_eq_zero.1 z').resolve_right one_ne_zero
    have n : -Complex.I * (Real.cos μ : ℂ) * Real.sin μ ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (by exact_mod_cast hc)) (by exact_mod_cast hs)
    have y := (mul_eq_zero.1 z'').resolve_left n
    linear_combination (b * p) * y - (a * b) * hp + (p * q) * hb
  · intro h k
    have x : star p * a - star b * q = 0 := by linear_combination (star p * star b) * h - (star p * a) * hb + (star b * q) * hp
    have x' : star a * p - star q * b = 0 := by
      have := congrArg star x
      simp only [star_sub, star_mul', star_star, star_zero] at this
      linear_combination this
    rw [e, x, x', mul_zero, mul_zero, zero_smul, zero_smul, fromBlocks_one]

end E8Action.StayStep
