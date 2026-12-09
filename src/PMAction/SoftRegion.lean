import PMAction.RealEmission

/-!
# The soft region is uniformly small (bridge task B4 (ii), the joint limit)

At every finite torus the inclusive rate is one finite norm (`InclusiveRate.optical`): real and
virtual emission are its pieces and nothing is subtracted. Split it at photon momentum `δ`. Above
`δ`, the substrate's integrand tends to the continuum's (`RealEmission.substrate_rate_tendsto`).
Below `δ`, this module shows the share is at most `O(δ²)`, uniformly in the torus and the spacing.
Then the whole tends to the continuum's inclusive rate (`joint_limit`).

* The soft modes. On the torus of side `2πn`, photon momenta are `k = c/n`, `c ∈ ℤ³`
  (`StateCounting`). The modes with `|cⱼ| ≤ M` are `box M`, `(2M+1)³` of them (`card_box`).
* `inv_sum_le`: `Σ_{c ∈ box M, c ≠ 0} 1/|c| ≤ 13 M (M+1)`. The shell `box (M+1) \ box M` has
  `24 (M+1)² + 2` modes, each with `|c| ≥ M + 1` (`nrm_ge`). This is the lattice form of
  `∫_{|k|<δ} d³k/|k| = 2π δ²`.
* `soft_share_le`: if the combined (real plus virtual) soft integrand is at most `C/|k|`, its share
  over `box M`, per `n³` states, is at most `13 C ((M+1)/n)²`. With `M ≈ δ n` this is `O(δ²)`, the
  same bound at every torus.
* Where `C/|k|` comes from (`eikonal_recoil`): the soft photon couples through the eikonal current,
  `|J| ≤ c/ω`; the substrate's photon energy is at least `2|k|/π` (`kin_lower`, the light line's
  `sin x ≥ 2x/π`); and the inclusive combination is a difference of Born rates at recoil `k`, at
  most `K|k|`. So `|J² ΔB| ≤ c² π² K/(4|k|)`. The eikonal bound and the recoil constant are
  properties of the tree amplitude; the energy bound is the substrate's.
* `joint_limit`: the `ε/3` argument. For each `δ` the hard part converges; the soft part is at
  most `B δ²` at every large torus; the continuum hard part tends to the inclusive value as
  `δ → 0`. So the substrate's inclusive sequence tends to the continuum's inclusive value, with
  spacing and volume taken together.
-/

noncomputable section
namespace PMAction.SoftRegion
open Filter Topology PMAction.DomainWallSpectrum

/-- The soft modes: integer labels with every component at most `M`. -/
def box (M : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

/-- The Euclidean length of a label. -/
def nrm (c : Fin 3 → ℤ) : ℝ := Real.sqrt (∑ j, ((c j : ℝ)) ^ 2)

lemma card_Icc_nat (M : ℕ) : (Finset.Icc (-(M : ℤ)) M).card = 2 * M + 1 := by
  rw [Int.card_Icc]; omega

/-- `(2M+1)³` soft modes. -/
lemma card_box (M : ℕ) : (box M).card = (2 * M + 1) ^ 3 := by
  rw [box, Fintype.card_piFinset_const, card_Icc_nat]

lemma box_mono {M N : ℕ} (h : M ≤ N) : box M ⊆ box N := by
  intro c hc
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hc ⊢
  intro j
  have := hc j
  constructor <;> omega

lemma zero_mem_box (M : ℕ) : (0 : Fin 3 → ℤ) ∈ box M := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
  intro _
  constructor <;> omega

/-- **The shell's modes have length at least `M + 1`.** -/
lemma nrm_ge {M : ℕ} {c : Fin 3 → ℤ} (h1 : c ∈ box (M + 1)) (h2 : c ∉ box M) :
    (M : ℝ) + 1 ≤ nrm c := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at h2
  obtain ⟨j, hj⟩ := h2
  have hz : (M : ℤ) + 1 ≤ |c j| := by
    rcases not_and_or.mp hj with h | h
    · exact le_abs.mpr (Or.inr (by omega))
    · exact le_abs.mpr (Or.inl (by omega))
  have hr : (M : ℝ) + 1 ≤ |(c j : ℝ)| := by exact_mod_cast hz
  rw [← Real.sqrt_sq_eq_abs] at hr
  exact hr.trans (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((c i : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)))

/-- `1/|c|`, with the zero mode removed. -/
def g0 (c : Fin 3 → ℤ) : ℝ := if c = 0 then 0 else 1 / nrm c

lemma g0_nonneg (c : Fin 3 → ℤ) : 0 ≤ g0 c := by
  unfold g0
  split_ifs
  · exact le_refl 0
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- **`Σ_{c ∈ box M, c ≠ 0} 1/|c| ≤ 13 M (M+1)`.** -/
theorem inv_sum_le (M : ℕ) : ∑ c ∈ box M, g0 c ≤ 13 * (M : ℝ) * (M + 1) := by
  induction M with
  | zero =>
    have h0 : ∀ c ∈ box 0, g0 c = 0 := by
      intro c hc
      have hc0 : c = 0 := by
        funext j
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, neg_zero] at hc
        have := hc j
        simp only [Pi.zero_apply]
        omega
      simp [g0, hc0]
    rw [Finset.sum_eq_zero h0]
    norm_num
  | succ M ih =>
    have hsub := box_mono (Nat.le_succ M)
    rw [← Finset.sum_sdiff hsub]
    have hM : (0 : ℝ) < M + 1 := by positivity
    have hshell : ∀ c ∈ box (M + 1) \ box M, g0 c ≤ 1 / ((M : ℝ) + 1) := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      have hne : c ≠ 0 := fun h => hc.2 (h ▸ zero_mem_box M)
      have hn := nrm_ge hc.1 hc.2
      unfold g0
      rw [if_neg hne]
      exact one_div_le_one_div_of_le hM hn
    have hcard : (((box (M + 1) \ box M).card : ℕ) : ℝ) =
        (2 * (M : ℝ) + 3) ^ 3 - (2 * M + 1) ^ 3 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [card_box, card_box] at h
      have h' : (((box (M + 1) \ box M).card : ℕ) : ℝ) + (((2 * M + 1) ^ 3 : ℕ) : ℝ) =
          (((2 * (M + 1) + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linear_combination h'
    have hsum := Finset.sum_le_card_nsmul _ _ _ hshell
    rw [nsmul_eq_mul, hcard] at hsum
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : ((2 * (M : ℝ) + 3) ^ 3 - (2 * M + 1) ^ 3) * (1 / ((M : ℝ) + 1)) ≤
        26 * ((M : ℝ) + 1) := by
      rw [mul_one_div, div_le_iff₀ hM]
      nlinarith [sq_nonneg (M : ℝ)]
    have e : 13 * (M : ℝ) * (M + 1) + 26 * (M + 1) = 13 * ((M : ℝ) + 1) * ((M : ℝ) + 1 + 1) := by
      ring
    push_cast
    linarith

/-- **The soft share is `O(((M+1)/n)²)`.** If the soft integrand is at most `C/|k| = C n/|c|`
off the zero mode and vanishes there, its sum over `box M` per `n³` states is at most
`13 C ((M+1)/n)²`. -/
theorem soft_share_le {n : ℕ} (hn : 0 < n) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (g : (Fin 3 → ℤ) → ℝ) (hg : ∀ c, c ≠ 0 → |g c| ≤ C * n / nrm c) (hg0 : g 0 = 0) :
    |∑ c ∈ box M, g c| / (n : ℝ) ^ 3 ≤ 13 * C * (((M : ℝ) + 1) / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ c ∈ box M, |g c| ≤ C * n * g0 c := by
    intro c _
    by_cases h : c = 0
    · subst h
      simp [hg0, g0]
    · rw [show g0 c = 1 / nrm c from if_neg h, mul_one_div]
      exact hg c h
  have h3 : |∑ c ∈ box M, g c| ≤ C * n * (13 * (M : ℝ) * (M + 1)) := by
    calc |∑ c ∈ box M, g c| ≤ ∑ c ∈ box M, |g c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ box M, C * n * g0 c := Finset.sum_le_sum h1
      _ = C * n * ∑ c ∈ box M, g0 c := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_sum_le M) (by positivity)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h4 : C * n * (13 * (M : ℝ) * (M + 1)) ≤ 13 * C * ((M : ℝ) + 1) ^ 2 * n := by
    have hMm : (M : ℝ) * (M + 1) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hMm (show (0 : ℝ) ≤ 13 * C * n by positivity)
    nlinarith
  have e : 13 * C * (((M : ℝ) + 1) / n) ^ 2 * (n : ℝ) ^ 3 = 13 * C * ((M : ℝ) + 1) ^ 2 * n := by
    rw [show 13 * C * (((M : ℝ) + 1) / n) ^ 2 * (n : ℝ) ^ 3 =
        13 * C * ((M : ℝ) + 1) ^ 2 * n * ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) by ring,
      div_self (pow_pos hn' 2).ne', mul_one]
  rw [div_le_iff₀ (by positivity), e]
  linarith

/-- `sin² x ≥ (4/π²) x²` on `|x| ≤ π/2` (Jordan). -/
lemma sin_sq_lower (x : ℝ) (hx : |x| ≤ Real.pi / 2) : 4 / Real.pi ^ 2 * x ^ 2 ≤ Real.sin x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → 4 / Real.pi ^ 2 * y ^ 2 ≤ Real.sin y ^ 2 := by
    intro y hy0 hy1
    have h := Real.mul_le_sin hy0 hy1
    have h0 : 0 ≤ 2 / Real.pi * y := by positivity
    calc 4 / Real.pi ^ 2 * y ^ 2 = (2 / Real.pi * y) ^ 2 := by ring
      _ ≤ Real.sin y ^ 2 := pow_le_pow_left₀ h0 h 2
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · have := key (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)
    rwa [Real.sin_neg, neg_sq, neg_sq] at this

/-- **The substrate's photon is never slower than `2/π`**: `kin a p ≥ (4/π²) |p|²` while
`|a pⱼ| ≤ π/2`. -/
theorem kin_lower {a : ℝ} (ha : 0 < a) (p : Fin 3 → ℝ) (hp : ∀ j, |a * p j| ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * SpatialContinuum.psq p ≤ RealEmission.kin a p := by
  unfold RealEmission.kin SpatialContinuum.psq kineticNorm
  rw [le_div_iff₀ (by positivity), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have := sin_sq_lower (a * p j) (hp j)
  calc 4 / Real.pi ^ 2 * p j ^ 2 * a ^ 2 = 4 / Real.pi ^ 2 * (a * p j) ^ 2 := by ring
    _ ≤ _ := this

/-- **The combined soft integrand is at most `C/|k|`.** With eikonal current `|J| ≤ c/ω`, photon
energy `ω ≥ 2q/π` (`q = |k|`) and a recoil difference `|ΔB| ≤ K q`. -/
theorem eikonal_recoil {J ω dB c K q : ℝ} (hq : 0 < q) (hω : 2 * q / Real.pi ≤ ω)
    (hJ : |J| ≤ c / ω) (hdB : |dB| ≤ K * q) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    |J ^ 2 * dB| ≤ c ^ 2 * Real.pi ^ 2 * K / (4 * q) := by
  have hq' : 0 < 2 * q / Real.pi := by positivity
  have hω0 : 0 < ω := hq'.trans_le hω
  have hJ' : |J| ≤ c * Real.pi / (2 * q) := by
    refine hJ.trans ?_
    calc c / ω ≤ c / (2 * q / Real.pi) := div_le_div_of_nonneg_left hc hq' hω
      _ = c * Real.pi / (2 * q) := div_div_eq_mul_div _ _ _
  have hJ2 : J ^ 2 ≤ (c * Real.pi / (2 * q)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hJ' 2
  rw [abs_mul, abs_of_nonneg (sq_nonneg J)]
  calc J ^ 2 * |dB| ≤ (c * Real.pi / (2 * q)) ^ 2 * (K * q) :=
        mul_le_mul hJ2 hdB (abs_nonneg _) (sq_nonneg _)
    _ = c ^ 2 * Real.pi ^ 2 * K / (4 * q) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      ring

/-- **The joint limit** (spacing and volume together). The substrate's inclusive sequence `A n`
splits at every `δ > 0` into a hard part converging to the continuum's `Lδ δ` and a soft part at
most `B δ²` at every large torus; `Lδ δ → L` as `δ → 0`. Then `A n → L`. -/
theorem joint_limit (A : ℕ → ℝ) (L B : ℝ) (hard soft : ℝ → ℕ → ℝ) (Lδ : ℝ → ℝ)
    (hsplit : ∀ δ > 0, ∀ n, A n = hard δ n + soft δ n)
    (hhard : ∀ δ > 0, Tendsto (hard δ) atTop (𝓝 (Lδ δ)))
    (hsoft : ∀ δ > 0, ∀ᶠ n in atTop, |soft δ n| ≤ B * δ ^ 2)
    (hL : Tendsto Lδ (𝓝[>] 0) (𝓝 L)) : Tendsto A atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hB : Tendsto (fun δ : ℝ => B * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => B * δ ^ 2) (𝓝 0) (𝓝 (B * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    rw [show B * (0 : ℝ) ^ 2 = 0 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  have e1 := (Metric.tendsto_nhds.mp hL) (ε / 3) hε3
  have e2 := (Metric.tendsto_nhds.mp hB) (ε / 3) hε3
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((e1.and e2).and eventually_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hhard δ hδ0) (ε / 3) hε3
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hsoft δ hδ0)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (le_of_max_le_left hn)
  have hb := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq] at ha h1 h2 ⊢
  rw [sub_zero] at h2
  have hb' : B * δ ^ 2 < ε / 3 := lt_of_abs_lt h2
  rw [hsplit δ hδ0 n]
  calc |hard δ n + soft δ n - L|
      = |(hard δ n - Lδ δ) + soft δ n + (Lδ δ - L)| := by congr 1; ring
    _ ≤ |hard δ n - Lδ δ| + |soft δ n| + |Lδ δ - L| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end PMAction.SoftRegion
