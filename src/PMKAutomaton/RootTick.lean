import PMKAutomaton.RootFermion
import PMAction.OrderedProduct
import PMAction.Execution.TickSplit

/-!
# The aligned-root tick is `exp(-iτH)` to second order

The aligned-root walk's tick at momentum `k` is an ordered product: each of the 24 roots
(`AlignedRootWalk.order`) rotates its Fourier symbol `S_r(k)` (`RootLinkSymbol.matrix (link r)
(character r k)`, the completed cubic rotation `axisStep`, `AlignedRootWalk.step_plane`) at half
angle, then the on-site factor, then the roots in reverse order (`AlignedWalk.tick`). The angle of
root `r` is `-a_r τ/2`, the sign that makes the rotation run as `exp(-iτH)`.

* `mode_close`: `exp(-iτH)` is `1 − iτH` up to `(‖H‖³ e^{‖H‖} + ‖H‖²/2) τ²` for `0 ≤ τ ≤ 1`.
* `axis_close`: a completed rotation `axisStep S (cos θ) (i sin θ)` is `1 + iθS` up to
  `θ²/2 ‖S‖² + |θ|³/6 ‖S‖`.
* `symbol_norm_le`: `‖S_r(k)‖ ≤ ‖link r‖ + ‖(link r)ᴴ‖` for every momentum (the character has
  modulus one), so one constant serves every `k`.
* `root_tick_exp`: `‖rootTick a m0 k τ − exp(−iτ WilsonRoots.hamiltonian a m0 k)‖ ≤ C τ²` for
  `0 ≤ τ ≤ 1`, with `C` independent of `k` (`OrderedProduct.list_product`, `prodRem_scale`).

With `ClockAxis` (one tick is one lattice step along the photon's time axis) this puts the fermion's
tick and the photon's D₄ time on one clock: the clock-slice candidate `root_tick_exp` of the
PMAction TODO.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PMKAutomaton.RootTick
open Matrix NormedSpace PMAction PMAction.ConcreteFermion PMKAutomaton.AlignedRootWalk
  PMKAutomaton.WilsonRoots
open scoped Matrix.Norms.Operator
local instance {n : Type*} [Fintype n] : TopologicalSpace (Matrix n n ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local notation "M" => Matrix PMAction.ConcreteFermion.Sites PMAction.ConcreteFermion.Sites ℂ

/-- **The exponential to first order.** -/
lemma mode_close (H : M) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖PMAction.Execution.ModeRecord.modeUpdate H τ - (1 + τ • ((-Complex.I) • H))‖ ≤
      (‖H‖ ^ 3 * Real.exp ‖H‖ + ‖H‖ ^ 2 / 2) * τ ^ 2 := by
  have he : PMAction.Execution.ModeRecord.modeUpdate H τ = exp (τ • ((-Complex.I) • H)) := by
    unfold PMAction.Execution.ModeRecord.modeUpdate
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    exact congrArg (fun c : ℂ => c • H) (mul_comm _ _)
  set h := ‖H‖ with hdef
  have h0 : 0 ≤ h := norm_nonneg _
  have hz : ‖τ • ((-Complex.I) • H)‖ ≤ τ * h := by
    rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Real.norm_eq_abs,
      abs_of_nonneg hτ0]
  rw [he]
  refine (PMAction.Execution.TickSplit.exp_rem _ hz).trans ?_
  have h1 : (τ * h) ^ 3 ≤ h ^ 3 * τ ^ 2 := by
    have : τ ^ 3 ≤ τ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (pow_nonneg h0 3)
    nlinarith
  have h2 : Real.exp (τ * h) ≤ Real.exp h := Real.exp_le_exp.2 (by nlinarith)
  have h3 : (τ * h) ^ 3 * Real.exp (τ * h) ≤ h ^ 3 * τ ^ 2 * Real.exp h :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  nlinarith [h3]

/-- **A completed rotation to first order.** -/
lemma axis_close (S : M) {σ θ : ℝ} (hS : ‖S‖ ≤ σ) :
    ‖PMAction.ConfinedCarrier.axisStep S (Real.cos θ) (Complex.I * Real.sin θ) -
        (1 + (Complex.I * θ) • S)‖ ≤ θ ^ 2 / 2 * σ ^ 2 + |θ| ^ 3 / 6 * σ := by
  have hσ : 0 ≤ σ := (norm_nonneg _).trans hS
  have e : PMAction.ConfinedCarrier.axisStep S (Real.cos θ) (Complex.I * Real.sin θ) -
      (1 + (Complex.I * θ) • S) =
        ((Real.cos θ - 1 : ℝ) : ℂ) • (S * S) + (Complex.I * ((Real.sin θ - θ : ℝ) : ℂ)) • S := by
    simp only [PMAction.ConfinedCarrier.axisStep]
    push_cast
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hc : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      have h2 := Real.cos_le_one θ
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hSS : ‖S * S‖ ≤ σ ^ 2 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg S])
    exact mul_le_mul hc hSS (norm_nonneg _) (by positivity)
  · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le θ
    exact mul_le_mul hs hS (norm_nonneg _) (by positivity)

/-- The character has modulus one. -/
lemma character_norm (d : Datum) (k : Fin 3 → ℝ) : ‖character d k‖ = 1 := by
  have e : character d k = Complex.exp ((datumPhase d k : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold character
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- The root symbol at momentum `k`. -/
def symbol (k : Fin 3 → ℝ) (r : AlignedRootWalk.Root) : M :=
  RootLinkSymbol.matrix (link r) (character (rootKind r, displacement r) k)

/-- **One constant bounds every root symbol at every momentum.** -/
lemma symbol_norm_le (k : Fin 3 → ℝ) (r : AlignedRootWalk.Root) :
    ‖symbol k r‖ ≤ ‖link r‖ + ‖(link r)ᴴ‖ := by
  unfold symbol RootLinkSymbol.matrix
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, character_norm, RCLike.star_def, RCLike.norm_conj, character_norm,
    one_mul, one_mul]

/-- The angle of root `r`. -/
def angle (a : Fin 3 → ℝ) (τ : ℝ) (r : AlignedRootWalk.Root) : ℝ := -(a (rootKind r) * τ / 2)

/-- The factor of root `r`. -/
def factor (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) (τ : ℝ) (r : AlignedRootWalk.Root) : M :=
  PMAction.ConfinedCarrier.axisStep (symbol k r) (Real.cos (angle a τ r))
    (Complex.I * Real.sin (angle a τ r))

/-- **The aligned-root tick** at momentum `k`: the roots at half angle, the on-site factor, the
roots in reverse. -/
def rootTick (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) (τ : ℝ) : M :=
  (AlignedRootWalk.order.map (factor a k τ)).prod *
    PMAction.Execution.ModeRecord.modeUpdate (onsite m0) τ *
      (AlignedRootWalk.order.reverse.map (factor a k τ)).prod

lemma map_smul_sum {ι : Type*} (l : List ι) (c : ℂ) (g : ι → M) :
    (l.map fun r => c • g r).sum = c • (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.map_cons, List.sum_cons, smul_add, ih]

lemma map_sum_norm_le {ι : Type*} (l : List ι) (f : ι → M) {α : ℝ} (hf : ∀ r ∈ l, ‖f r‖ ≤ α) :
    ‖(l.map f).sum‖ ≤ l.length * α := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hf x List.mem_cons_self
    have h2 := ih fun r hr => hf r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (f x) (l.map f).sum]

/-- The rate bound and the symbol bound. -/
def rateBound (a : Fin 3 → ℝ) : ℝ := |a 0| + |a 1| + |a 2|
def symbolBound : ℝ := (AlignedRootWalk.order.map fun r => ‖link r‖ + ‖(link r)ᴴ‖).sum

lemma rate_le (a : Fin 3 → ℝ) (t : Fin 3) : |a t| ≤ rateBound a := by
  unfold rateBound
  fin_cases t <;> simp <;> linarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (a 2)]

lemma link_le_bound (r : AlignedRootWalk.Root) (hr : r ∈ AlignedRootWalk.order) :
    ‖link r‖ + ‖(link r)ᴴ‖ ≤ symbolBound := by
  unfold symbolBound
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hr)
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  positivity

lemma symbolBound_nonneg : 0 ≤ symbolBound := by
  unfold symbolBound
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  positivity

/-- **The aligned-root tick is `exp(−iτH)` to second order**, uniformly in the momentum. -/
theorem root_tick_exp (a : Fin 3 → ℝ) (m0 : ℝ) :
    ∃ C : ℝ, ∀ (k : Fin 3 → ℝ) {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      ‖rootTick a m0 k τ -
          PMAction.Execution.ModeRecord.modeUpdate (WilsonRoots.hamiltonian a m0 k) τ‖ ≤
        C * τ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = rateBound a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = symbolBound := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ‖onsite m0‖ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = AlignedRootWalk.order.length := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; unfold rateBound; positivity
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact symbolBound_nonneg
  have h0 : 0 ≤ h := by rw [hh]; exact norm_nonneg _
  have rateA : ∀ t, |a t| ≤ A := fun t => hA ▸ rate_le a t
  have symσ : ∀ (k : Fin 3 → ℝ) (r : AlignedRootWalk.Root), r ∈ AlignedRootWalk.order →
      ‖symbol k r‖ ≤ σ := fun k r hr => hσ ▸ (symbol_norm_le k r).trans (link_le_bound r hr)
  obtain ⟨B, hB⟩ : ∃ B, B = A * σ + h := ⟨_, rfl⟩
  obtain ⟨Hb, hHb⟩ : ∃ Hb, Hb = (n : ℝ) * (A * σ) + h := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = A ^ 2 * σ ^ 2 + A ^ 3 * σ + (h ^ 3 * Real.exp h + h ^ 2 / 2) :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  refine ⟨PMAction.OrderedProduct.prodRem (2 * n + 1) B ρ +
    (Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2), fun k τ hτ0 hτ1 => ?_⟩
  have hτ3 : τ ^ 3 ≤ τ ^ 2 := by nlinarith
  -- the root increments
  set inc : AlignedRootWalk.Root → M := fun r =>
    ((τ / 2 : ℝ) : ℂ) • ((-Complex.I) • ((a (rootKind r) : ℂ) • symbol k r)) with hinc
  have hfac : ∀ r ∈ AlignedRootWalk.order, ‖factor a k τ r - (1 + inc r)‖ ≤ ρ * τ ^ 2 := by
    intro r hr
    have hS := symσ k r hr
    have hc := axis_close (symbol k r) (θ := angle a τ r) hS
    have e : (Complex.I * (angle a τ r : ℂ)) • symbol k r = inc r := by
      simp only [hinc, angle]
      rw [smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [e] at hc
    refine hc.trans ?_
    have ha := rateA (rootKind r)
    have hθ : |angle a τ r| ≤ A * τ := by
      unfold angle
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hτ0, abs_two]
      nlinarith [abs_nonneg (a (rootKind r))]
    have hθ2 : angle a τ r ^ 2 ≤ (A * τ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    have hθ3 : |angle a τ r| ^ 3 ≤ (A * τ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
    have t1 : angle a τ r ^ 2 / 2 * σ ^ 2 ≤ A ^ 2 * σ ^ 2 * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg σ)
      nlinarith [sq_nonneg (A * σ * τ)]
    have t2 : |angle a τ r| ^ 3 / 6 * σ ≤ A ^ 3 * σ * τ ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right hθ3 hσ0
      have h4 : (A * τ) ^ 3 * σ ≤ A ^ 3 * σ * τ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hτ3 (mul_nonneg (pow_nonneg hA0 3) hσ0)
        nlinarith
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg (angle a τ r)) 3) hσ0]
    have t3 : 0 ≤ (h ^ 3 * Real.exp h + h ^ 2 / 2) * τ ^ 2 := by positivity
    rw [hρ]
    nlinarith
  have hinc_le : ∀ r ∈ AlignedRootWalk.order, ‖inc r‖ ≤ B * τ := by
    intro r hr
    have hS := symσ k r hr
    simp only [hinc, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
      one_mul]
    rw [abs_of_nonneg (by linarith : 0 ≤ τ / 2)]
    have ha := rateA (rootKind r)
    have hm : |a (rootKind r)| * ‖symbol k r‖ ≤ A * σ := mul_le_mul ha hS (norm_nonneg _) hA0
    rw [hB]
    nlinarith [mul_nonneg (abs_nonneg (a (rootKind r))) (norm_nonneg (symbol k r))]
  -- the on-site factor
  set q : M := (τ : ℂ) • ((-Complex.I) • onsite m0) with hq
  have hQ : ‖PMAction.Execution.ModeRecord.modeUpdate (onsite m0) τ - (1 + q)‖ ≤ ρ * τ ^ 2 := by
    have hm := mode_close (onsite m0) hτ0 hτ1
    rw [← hh, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] at hm
    rw [hq, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine hm.trans ?_
    rw [hρ]
    have : 0 ≤ (A ^ 2 * σ ^ 2 + A ^ 3 * σ) * τ ^ 2 := by positivity
    nlinarith
  have hq_le : ‖q‖ ≤ B * τ := by
    simp only [hq, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
      one_mul]
    rw [abs_of_nonneg hτ0, ← hh, hB]
    have : 0 ≤ A * σ * τ := by positivity
    nlinarith
  -- the list
  set Q := PMAction.Execution.ModeRecord.modeUpdate (onsite m0) τ with hQdef
  set fw := AlignedRootWalk.order.map fun r => (factor a k τ r, inc r) with hfw
  set L := fw ++ [(Q, q)] ++ fw.reverse with hL
  have hmem : ∀ p ∈ L, (∃ r ∈ AlignedRootWalk.order, p = (factor a k τ r, inc r)) ∨ p = (Q, q) := by
    intro p hp
    rw [hL, List.mem_append, List.mem_append, List.mem_singleton, List.mem_reverse] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact Or.inl ⟨r, hr, rfl⟩
  have hF : ∀ p ∈ L, ‖p.1 - (1 + p.2)‖ ≤ ρ * τ ^ 2 := by
    intro p hp
    rcases hmem p hp with ⟨r, hr, rfl⟩ | rfl
    · exact hfac r hr
    · exact hQ
  have hI : ∀ p ∈ L, ‖p.2‖ ≤ B * τ := by
    intro p hp
    rcases hmem p hp with ⟨r, hr, rfl⟩ | rfl
    · exact hinc_le r hr
    · exact hq_le
  have hlen : L.length = 2 * n + 1 := by
    rw [hL, hfw, hn]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_singleton]
    omega
  have hprod := PMAction.OrderedProduct.list_product L hF hI
  have hscale := PMAction.OrderedProduct.prodRem_scale (2 * n + 1) hB0 hρ0 hτ0 hτ1
  rw [hlen] at hprod
  have hprod' := hprod.trans hscale
  -- the product is the tick
  have hf1 : fw.map Prod.fst = AlignedRootWalk.order.map (factor a k τ) := by
    rw [hfw, List.map_map]; rfl
  have hs1 : fw.map Prod.snd = AlignedRootWalk.order.map inc := by
    rw [hfw, List.map_map]; rfl
  have htick : (L.map Prod.fst).prod = rootTick a m0 k τ := by
    rw [hL, List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_reverse,
      hf1, ← List.map_reverse]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  -- the increments sum to -iτH
  obtain ⟨G, hG⟩ : ∃ G, G = (AlignedRootWalk.order.map fun r => (a (rootKind r) : ℂ) • symbol k r).sum :=
    ⟨_, rfl⟩
  have hHroot : WilsonRoots.hamiltonian a m0 k = G + onsite m0 := by
    rw [← root_hamiltonian_eq, hG]; rfl
  have hS : (AlignedRootWalk.order.map inc).sum = ((τ / 2 : ℝ) : ℂ) • ((-Complex.I) • G) := by
    rw [hinc, map_smul_sum, map_smul_sum, hG]
  have hsum : (L.map Prod.snd).sum = τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k) := by
    rw [hL, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_reverse,
      List.sum_reverse, hs1, hS, hHroot]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    module
  rw [htick, hsum] at hprod'
  -- the Hamiltonian's norm
  have hH : ‖WilsonRoots.hamiltonian a m0 k‖ ≤ Hb := by
    rw [hHroot, hHb]
    have hl := map_sum_norm_le AlignedRootWalk.order (fun r => (a (rootKind r) : ℂ) • symbol k r)
      (α := A * σ) (fun r hr => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (rateA (rootKind r)) (symσ k r hr) (norm_nonneg _) hA0)
    rw [← hG, ← hn] at hl
    rw [← hh] at *
    linarith [norm_add_le G (onsite m0)]
  have hmode := mode_close (WilsonRoots.hamiltonian a m0 k) hτ0 hτ1
  have hmono : ‖WilsonRoots.hamiltonian a m0 k‖ ^ 3 * Real.exp ‖WilsonRoots.hamiltonian a m0 k‖ +
      ‖WilsonRoots.hamiltonian a m0 k‖ ^ 2 / 2 ≤ Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2 := by
    have hn0 := norm_nonneg (WilsonRoots.hamiltonian a m0 k)
    have p3 := pow_le_pow_left₀ hn0 hH 3
    have p2 := pow_le_pow_left₀ hn0 hH 2
    have ex := Real.exp_le_exp.2 hH
    have := mul_le_mul p3 ex (Real.exp_pos _).le (pow_nonneg (hn0.trans hH) 3)
    linarith
  have hmode' := hmode.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg τ))
  calc ‖rootTick a m0 k τ -
        PMAction.Execution.ModeRecord.modeUpdate (WilsonRoots.hamiltonian a m0 k) τ‖
      = ‖(rootTick a m0 k τ - (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k))) -
          (PMAction.Execution.ModeRecord.modeUpdate (WilsonRoots.hamiltonian a m0 k) τ -
            (1 + τ • ((-Complex.I) • WilsonRoots.hamiltonian a m0 k)))‖ := by
        congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ PMAction.OrderedProduct.prodRem (2 * n + 1) B ρ * τ ^ 2 +
          (Hb ^ 3 * Real.exp Hb + Hb ^ 2 / 2) * τ ^ 2 := add_le_add hprod' hmode'
    _ = _ := by ring

end PMKAutomaton.RootTick
