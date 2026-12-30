import E8Transitions.LinkPair
import E8Transitions.LightMatter

/-!
# Does one charge give off one wave of light?

**The record** is a wave of matter on the silent hops (`RootHop.wave_held`). **Its operation** is a hop, and a hop has to write its link (`E8Action.LinkWorld.must_write`). **Its price** is the rate `omega m p`. This module has the matrix element of the hop between two waves of matter and one wave of light, and asks when the bills agree. Along an axis, with the light across the way. The price of a hop is one.

**1. The amplitude.** `recoil`: from the momentum `p` to `r`, with light of the momentum `p − r`, for the same spin. The recoil is in it. `vacuum_block`: it is the block of the joint total `LightMatter.generator` from no light to one wave. `vertex_error`: it differs from the one of long waves by a part of second order in the momentum. `same_contact`: two waves with one polarization have a contact, and two that are crossed have none (`SilentPair.no_contact`). It is of second order in the light, so it is not in the amplitude for one wave.

**2. The bills can agree.** `allowed`: for one mass and momentum the charge comes to rest, the light takes all, both the rate and the momentum are kept, and the amplitude is not zero. So on the lattice nothing forbids a free charge to give off light. For space without a lattice it is forbidden.

**3. When?** `sheds`: a charge that is faster than long light (`4√2`) has more than enough for a long wave of light. `fast_sheds`: this is so if `m ≤ 16 (1 − cos q)`, with a momentum up to a quarter turn. For small `q` this is `q² ≥ m/8`. By number the border is `q² = (√2 − 1) m/4`, and there the rate is `1.82/√m` times that at rest. This is what it has enough for. That it goes off is not shown, so this is no top for the speed yet. By number a slower charge holds. For a charge that comes to rest this is proved (`LightSpeed.equal_holds`).

**What this is not.**
* No rate of decay. How long it takes is not worked out.
* The start is a free wave of matter, without the field that goes with a charge. A charge that is held together with its field gives off nothing (`Write.stationary`).
* The light is the wave that `LightMatter` uses. That the unit which the hop writes on its link is this wave, and not the field that goes with the charge, is not shown. `link_increment`: the price that a hop writes depends on what is on the link, so it is not the rate of a wave.
-/

noncomputable section
namespace E8Transitions.Emission
open Matrix E8Action ConcreteFermion RootHop SilentLight SilentPair LinkPair Filter Topology

/-! ## The amplitude -/

/-- **The amplitude, with the recoil.** Matter waves of unit size, light across the way with the momentum `p − r`. -/
theorem recoil (m p r : ℝ) :
    star (upper m r 0) ⬝ᵥ (vertex 1 (p+r) *ᵥ upper m p 0) =
    Complex.I * ((2 * A (p+r) * size m r * size m p *
      ((omega m r + evn m r) * odd p - odd r * (omega m p + evn m p)) : ℝ) : ℂ) := by
  rw [(transverse _).1]
  simp [upper, alpha, mulVec, dotProduct, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1500000 in
/-- **It is the block of the joint total** from no light (part 3) to one wave (part 2). -/
theorem vacuum_block (m p k w g : ℝ) :
    (LightMatter.generator m p k w g 0 0).submatrix
      (fun i : Fin 4 => (2,i)) (fun i : Fin 4 => (3,i)) =
      (g : ℂ) • vertex 1 (p + (p-k)) := by
  rw [show p + (p-k) = 2*p-k by ring, (transverse _).1]
  ext i j
  have h : (LightMatter.generator m p k w g 0 0) (2,i) (3,j) =
      0 + 0 + (g:ℂ) * (0 + star (((Real.sqrt (((0:ℕ):ℝ)+1) : ℂ) •
      vertex 1 (2*p-k)) j i)) := by rfl
  rw [submatrix_apply, h, (transverse _).1]
  fin_cases i <;> fin_cases j <;> simp [alpha]

/-- **The amplitude differs from the one of long waves at second order.** -/
theorem vertex_error (x : ℝ) :
    A x - 4 * Real.sqrt 2 = -4 * Real.sqrt 2 * Real.sin (x/4)^2 := by
  unfold A
  rw [show x/2 = 2*(x/4) by ring, Real.cos_two_mul, Real.sin_sq]
  ring

/-- **Two waves of light with one polarization have a contact.** -/
theorem same_contact : contact 1 1 = (8 : ℂ) • beta := by
  simp [contact, six, Fin.sum_univ_succ]
  module

/-- What a hop adds to the price of a link that holds `n`. -/
theorem link_increment (q n : ℝ) :
    q * (n-1)^2/2 - q*n^2/2 = q*(1-2*n)/2 := by ring

/-! ## The bills -/

/-- **A free charge can give off light on the lattice.** Both bills agree and the amplitude is not zero. The mass is a witness and no reading of a particle. -/
theorem allowed :
    ∃ m k : ℝ, 0 < m ∧ 0 < k ∧ k < Real.pi ∧ omega m k < Real.pi ∧
      omega m k = omega m 0 + OpenRoom.lightRate k ∧
      star (upper m 0 0) ⬝ᵥ (vertex 1 k *ᵥ upper m k 0) ≠ 0 := by
  let m : ℝ := 13039 / 3915776
  let k := 2 * Real.arccos (255/256)
  have hm : 0 < m := by unfold m; norm_num
  have hk : 0 < k := mul_pos (by norm_num) (Real.arccos_pos.mpr (by norm_num))
  have kp : k < Real.pi := by
    have h := Real.arccos_lt_pi_div_two.mpr (show (0:ℝ) < 255/256 by norm_num)
    unfold k
    linarith
  have hc : Real.cos (k/2) = 255/256 := by
    unfold k
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_arccos] <;> norm_num
  have hc' : Real.cos k = 32257/32768 := by
    have t := Real.cos_two_mul (k/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
    rw [t, hc]
    norm_num
  have he : omega m k = m+1 := by
    have t := omega_square m k
    unfold odd evn at t
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sin_sq, hc'] at t
    have u : omega m k ^ 2 = (m+1)^2 := by rw [t]; unfold m; norm_num
    nlinarith [omega_pos hm k]
  have h0 : omega m 0 = m := by
    have t := omega_square m 0
    simp [odd, evn] at t
    nlinarith [omega_pos hm 0]
  refine ⟨m,k,hm,hk,kp,?_,?_,?_⟩
  · rw [he]; unfold m; linarith [Real.pi_gt_three]
  · have s0 : 0 < Real.sin (k/4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : Real.sin (k/4) ^ 2 = 1/512 := by
      have t := Real.cos_two_mul (k/4)
      rw [show 2*(k/4) = k/2 by ring, hc] at t
      nlinarith [Real.sin_sq_add_cos_sq (k/4)]
    have r : OpenRoom.lightRate k = 1 := by
      have p : 0 < OpenRoom.lightRate k := by unfold OpenRoom.lightRate; positivity
      have q : OpenRoom.lightRate k ^ 2 = 1 := by
        rw [OpenRoom.lightRate, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), s2]; norm_num
      nlinarith
    rw [he,h0,r]
  · have sz (x : ℝ) : size m x ≠ 0 := by
      intro h
      have t := size_square hm x
      simp [h] at t
    have ha : 0 < A k := by unfold A; rw [hc]; positivity
    have hd : 0 < odd k := mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hk kp)
    have t := recoil m k 0
    rw [add_zero, h0, show odd 0 = 0 by simp [odd],
      show evn m 0 = m by simp [evn], zero_mul, sub_zero] at t
    rw [t]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (sz 0))
        (sz k)) (mul_ne_zero (add_pos hm hm).ne' hd.ne')))

/-- **A charge that is faster than long light has enough for it.** -/
theorem sheds {m q : ℝ} (hm : 0 < m) (fast : 4 * Real.sqrt 2 < OpenRoom.speed m q) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), omega m (q - k) + OpenRoom.lightRate k < omega m q := by
  have a : HasDerivAt (fun k : ℝ => q - k) (-1) 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_sub q
  have b : HasDerivAt (fun k => omega m (q - k)) (OpenRoom.speed m q * -1) 0 :=
    HasDerivAt.comp (0:ℝ) (h₂ := omega m) (by simpa using OpenRoom.rate_deriv hm q) a
  have c : HasDerivAt OpenRoom.lightRate (4 * Real.sqrt 2) 0 := by
    have d : HasDerivAt (fun k : ℝ => k / 4) (1 / 4) 0 := (hasDerivAt_id' (0:ℝ)).div_const 4
    have e := (d.sin).const_mul (16 * Real.sqrt 2)
    refine e.congr_deriv ?_
    simp; ring
  have s := (b.add c).tendsto_slope_zero_right
  have n : OpenRoom.speed m q * -1 + 4 * Real.sqrt 2 < 0 := by linarith
  filter_upwards [s.eventually (gt_mem_nhds n), self_mem_nhdsWithin] with k h (pos : 0 < k)
  have z : OpenRoom.lightRate 0 = 0 := by simp [OpenRoom.lightRate]
  simp only [Pi.add_apply, zero_add, sub_zero, z, add_zero, smul_eq_mul] at h
  have := (pos_iff_neg_of_mul_neg h).1 (inv_pos.2 pos)
  linarith

/-- **This is so for each charge that is fast enough for its mass.** -/
theorem fast_sheds {m q : ℝ} (hm : 0 < m) (h0 : 0 < q) (h1 : q ≤ Real.pi / 2) (light : m ≤ 16 * (1 - Real.cos q)) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), omega m (q - k) + OpenRoom.lightRate k < omega m q := by
  refine sheds hm ?_
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - Real.cos q := ⟨_, rfl⟩
  have c : Real.cos q = 1 - u := by linarith
  have u1 : u ≤ 1 := by linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(Real.pi/2) ≤ q) h1]
  rw [← hu] at light
  have u0 : 0 < u := by linarith
  have s0 : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have s2 : Real.sin q ^ 2 = u * (2 - u) := by rw [Real.sin_sq, c]; ring
  have w := omega_pos hm q
  have w2 : omega m q ^ 2 = 32 * (u * (2 - u)) + (m + 8 * u) ^ 2 := by
    rw [omega_square, odd, evn, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), s2, c]; ring
  rw [OpenRoom.speed, lt_div_iff₀ w, c]
  refine lt_of_pow_lt_pow_left₀ 2 (by have : 0 < 8 + m - 4 * (1 - u) := by linarith
                                      positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), w2, mul_pow, mul_pow, s2]
  have key : (m + 8 * u) ^ 2 < 2 * (u * (2 - u)) * ((m + 4 * u) * (8 + m + 4 * u)) := by
    have v : 0 ≤ 1 - u := by linarith
    have e : 2 * (u * (2 - u)) * ((m + 4 * u) * (8 + m + 4 * u)) - (m + 8 * u) ^ 2
        = m * (16 * u - m) + 32 * u ^ 2 + 32 * u ^ 2 * (1 - u) * (1 + u) + 2 * u * m ^ 2 + 2 * m ^ 2 * u * (1 - u) + 16 * m * u ^ 2 * (1 - u) := by ring
    have a : 0 ≤ m * (16 * u - m) := mul_nonneg hm.le (by linarith)
    have : 0 < 2 * (u * (2 - u)) * ((m + 4 * u) * (8 + m + 4 * u)) - (m + 8 * u) ^ 2 := by rw [e]; positivity
    linarith
  nlinarith

end E8Transitions.Emission
