import ParticleSubstrate.Timeline
import E8Action.OneHop

/-!
# How far one pass reaches

A pass is the ordered product of the 24 root factors and the coin. A map has **reach one along an axis** (`E8Action.OneHop.Reach`) if it moves an amplitude by at most one step along the axis: its matrix at the momentum `t` is `e^{it} A + B + e^{-it} C`.

* `one_hop_law`: for unitary products this is a strong demand. If a list of root factors has reach one, then `sin² Φ = Σ |wᵢ|²`. `Φ` is the total angle of the factors with a step along the axis. `w` is the first change of the amplitude with the momentum.
* `no_order_one_hop`: **no order of the 24 roots has reach one, along any axis**, for each argument `0 < τ ≤ 1/2` and each coin. The angles along an axis add up to `(1 + 2√2)/3` for each unit of `τ`, and the amplitude can only move at the
  speed `1`. So paths of two steps are there and they do not cancel. `tick_not_one_hop`: this holds for `RefreshCost.serialTick` at the record tick `1/43`.
* `pair_merge`: a root and its opposite make one factor. `lines_in_order`: so the order of the repo is 20 factors of one step each. 20 stages are enough for a pass.
* `stages_fit`: two passes of 20 stages fit in a refresh and three do not.

**Numbers** (`tools/pass_reach.py`): the greatest reach of the pass of the repo is exactly 11 steps along `y` and `z` and 9 along `x`. So a pass needs from 11 to 20 stages. The reach adds up over passes: four passes reach 44 steps and a refresh has 43 ticks. So a refresh has at most three passes.

**What the bound rests on.** PM's Causality says that each state has a history. It does not say how far one update reaches (`PersistenceMechanics` `UpdateReach.any_reach`). `E8Transitions.Space.one_hop` is about forward messages, and the twelve slice roots take no tick there.
Paper II says the bound for the fermion amplitude itself: nearest neighbours for each clock cycle. With this reading a pass is not one tick, and the exact `exp(−iτH)` is not either. **The tick of E8 does not have this bound.** It is a pulse of one total (`E8Action.MirrorTick.one_bill`), and its edge is soft (`E8Transitions.Reach.edge`). So the theorems here are about the reach of a pass, and they do not count the passes of a refresh.
-/

noncomputable section
open Matrix
namespace ParticleSubstrate.PassReach
open AlignedRootWalk WilsonRoots E8Action E8Action.ConcreteFermion FixedWalk CommonResponse E8Action.OneHop

/-! ## One factor on a line of momenta -/

/-- A factor: its angle, its direction and its step along the axis. -/
abbrev Step := ℝ × (Fin 3 → ℝ) × ℤ

def lift (n : Fin 3 → ℝ) : Matrix Sites Sites ℂ := fromBlocks (along n) 0 0 (along n)

def alpha8 (i : Fin 3) : Matrix Sites Sites ℂ := fromBlocks (alpha i) 0 0 (alpha i)

def fac (q : Step) (t : ℝ) : Matrix Sites Sites ℂ :=
  (Real.cos q.1 : ℂ) • 1 + (Complex.I * Real.sin q.1) • RootLinkSymbol.matrix (lift q.2.1) (Complex.exp (Complex.I * (q.2.2 * t)))

def pass (l : List Step) (t : ℝ) : Matrix Sites Sites ℂ := (l.map (fac · t)).prod

/-- A state at rest with no preferred spin. -/
def probe : Sites → ℂ := Sum.elim ![1, 0, 1, 0] ![0, 1, 0, 1]

theorem lift_sum (n : Fin 3 → ℝ) : lift n + (lift n)ᴴ = WallCoin.beta8 := by
  rw [lift, fromBlocks_conjTranspose, fromBlocks_add, along_formula]
  simp only [conjTranspose_add, conjTranspose_smul, beta_hermitian.eq, (PinAction.spatial_hermitian _).eq, conjTranspose_zero, add_zero, WallCoin.beta8]
  have e : (1 / 2 : ℂ) • beta + (Complex.I / 2) • PinAction.spatial n + (star (1 / 2 : ℂ) • beta + star (Complex.I / 2) • PinAction.spatial n) = beta := by
    simp only [RCLike.star_def, map_div₀, map_one, Complex.conj_I, map_ofNat]; module
  rw [e]

theorem lift_diff (n : Fin 3 → ℝ) : lift n - (lift n)ᴴ = Complex.I • ∑ i, (n i : ℂ) • alpha8 i := by
  have e : along n - (along n)ᴴ = Complex.I • ∑ i, (n i : ℂ) • alpha i := by
    rw [along_formula]
    simp only [conjTranspose_add, conjTranspose_smul, beta_hermitian.eq, (PinAction.spatial_hermitian _).eq, RCLike.star_def, map_div₀, map_one, Complex.conj_I, map_ofNat]
    unfold PinAction.spatial; module
  rw [lift, fromBlocks_conjTranspose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← sub_eq_add_neg, e]
  simp only [alpha8, Fin.sum_univ_three, fromBlocks_smul, fromBlocks_add, smul_zero, conjTranspose_zero, neg_zero, add_zero]

theorem beta_probe : WallCoin.beta8 *ᵥ probe = probe := by
  ext x; rcases x with i | i <;> fin_cases i <;> simp [WallCoin.beta8, probe, beta, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]

theorem beta_alpha (i : Fin 3) : WallCoin.beta8 *ᵥ (alpha8 i *ᵥ probe) = -(alpha8 i *ᵥ probe) := by
  ext x; fin_cases i <;> rcases x with j | j <;> fin_cases j <;>
    simp [WallCoin.beta8, alpha8, alpha, probe, beta, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]

/-- **The three changes are at right angles.** -/
theorem nsq_moves (w : Fin 3 → ℂ) : nsq (∑ i, w i • alpha8 i *ᵥ probe) = 4 * ∑ i, Complex.normSq (w i) := by
  simp [nsq, alpha8, alpha, probe, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three, Complex.normSq_apply]
  ring

theorem nsq_probe (c : ℂ) : nsq (c • probe) = 4 * Complex.normSq c := by
  simp [nsq, probe, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Complex.normSq_apply]; ring

/-! ## The factors keep the norm -/

theorem unit_exp (m : ℤ) (t : ℝ) : Complex.exp (Complex.I * (m * t)) * star (Complex.exp (Complex.I * (m * t))) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem fac_unitary (q : Step) (t : ℝ) (h : lift q.2.1 * lift q.2.1 = 0) (h' : RootLinkSymbol.support (lift q.2.1) = 1) : (fac q t)ᴴ * fac q t = 1 := by
  have s := (RootLinkSymbol.square _ h _ (unit_exp q.2.2 t)).trans h'
  have a := (RootLinkSymbol.hermitian (lift q.2.1) (Complex.exp (Complex.I * (q.2.2 * t)))).eq
  unfold fac
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, a, conjTranspose_one]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, s, one_mul, mul_one]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have p : ((Real.cos q.1 : ℂ)) * Real.cos q.1 + Real.sin q.1 * Real.sin q.1 = 1 := by exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq q.1] : Real.cos q.1 * Real.cos q.1 + Real.sin q.1 * Real.sin q.1 = 1)
  have e : -Complex.I * (Real.sin q.1 : ℂ) * (Complex.I * Real.sin q.1) = Real.sin q.1 * Real.sin q.1 := by linear_combination (-(Real.sin q.1 : ℂ) * Real.sin q.1) * Complex.I_mul_I
  generalize RootLinkSymbol.matrix (lift q.2.1) (Complex.exp (Complex.I * (q.2.2 * t))) = S
  have : ((Real.cos q.1 : ℂ) * Real.cos q.1) • (1 : Matrix Sites Sites ℂ) + (-Complex.I * (Real.sin q.1 : ℂ) * (Complex.I * Real.sin q.1)) • 1 = 1 := by rw [e, ← add_smul, p, one_smul]
  calc _ = ((Real.cos q.1 : ℂ) * Real.cos q.1) • (1 : Matrix Sites Sites ℂ) + (-Complex.I * (Real.sin q.1 : ℂ) * (Complex.I * Real.sin q.1)) • 1 := by module
    _ = 1 := this

theorem nsq_kept (U : Matrix Sites Sites ℂ) (h : Uᴴ * U = 1) (x : Sites → ℂ) : nsq (U *ᵥ x) = nsq x := by
  unfold nsq
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- A list of true root steps. -/
def Good (l : List Step) : Prop := ∀ q ∈ l, lift q.2.1 * lift q.2.1 = 0 ∧ RootLinkSymbol.support (lift q.2.1) = 1 ∧ (q.2.2 = 0 ∨ q.2.2 = 1 ∨ q.2.2 = -1)

theorem pass_unitary (l : List Step) (h : Good l) (t : ℝ) : (pass l t)ᴴ * pass l t = 1 := by
  induction l with
  | nil => simp [pass]
  | cons q l ih =>
    have a := h q (List.mem_cons_self ..)
    have b := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    change (fac q t * pass l t)ᴴ * (fac q t * pass l t) = 1
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc _ (fac q t), fac_unitary q t a.1 a.2.1, one_mul, b]

/-! ## At rest, at the corner, and the first change -/

theorem fac_sign (q : Step) (t : ℝ) (σ : ℝ) (h : Complex.exp (Complex.I * (q.2.2 * t)) = σ) (hs : σ = 1 ∨ σ = -1) :
    fac q t *ᵥ probe = Complex.exp (Complex.I * (q.1 * σ : ℝ)) • probe := by
  unfold fac RootLinkSymbol.matrix
  rw [h, RCLike.star_def, Complex.conj_ofReal, ← smul_add, lift_sum, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, smul_mulVec, beta_probe, smul_smul, ← add_smul]
  congr 1
  rw [mul_comm Complex.I ((q.1 * σ : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hs with rfl | rfl <;> simp <;> ring

def total (l : List Step) (s : Step → ℝ) : ℝ := (l.map fun q => q.1 * s q).sum

theorem pass_sign (l : List Step) (t : ℝ) (s : Step → ℝ) (h : ∀ q ∈ l, Complex.exp (Complex.I * (q.2.2 * t)) = s q ∧ (s q = 1 ∨ s q = -1)) :
    pass l t *ᵥ probe = Complex.exp (Complex.I * (total l s : ℝ)) • probe := by
  induction l with
  | nil => simp [pass, total]
  | cons q l ih =>
    have a := h q (List.mem_cons_self ..)
    change (fac q t * pass l t) *ᵥ probe = _
    rw [← mulVec_mulVec, ih fun p hp => h p (List.mem_cons_of_mem _ hp), mulVec_smul, fac_sign q t _ a.1 a.2, smul_smul, ← Complex.exp_add]
    congr 2
    simp only [total, List.map_cons, List.sum_cons]; push_cast; ring

/-- The first change of the amplitude with the momentum, in the three directions. -/
def change : List Step → Fin 3 → ℂ
  | [], _ => 0
  | q :: l, i => -(Complex.I * Real.sin q.1 * q.2.2 * q.2.1 i) * Complex.exp (Complex.I * (total l fun _ => 1 : ℝ)) + Complex.exp (-(Complex.I * q.1)) * change l i

theorem change_le (l : List Step) (i : Fin 3) : ‖change l i‖ ≤ (l.map fun q => |q.1| * |(q.2.2 : ℝ)| * |q.2.1 i|).sum := by
  induction l with
  | nil => simp [change]
  | cons q l ih =>
    rw [change, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have e (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
      rw [norm_mul, e, mul_one, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)) (abs_nonneg _)
    · have e : ‖Complex.exp (-(Complex.I * q.1))‖ = 1 := by
        rw [show -(Complex.I * (q.1 : ℂ)) = ((-q.1 : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, e, one_mul]; exact ih

theorem fac_deriv (q : Step) (x y : Sites) : HasDerivAt (fun t => fac q t x y) ((-(Complex.I * Real.sin q.1 * q.2.2)) * (∑ i, (q.2.1 i : ℂ) • alpha8 i) x y) 0 := by
  have E (m : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m * t))) (Complex.I * m) 0 := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul m).const_mul Complex.I).cexp
    simpa using this
  have e : ∀ t : ℝ, fac q t x y = (Real.cos q.1 : ℂ) * (1 : Matrix Sites Sites ℂ) x y +
      Complex.I * Real.sin q.1 * (Complex.exp (Complex.I * (q.2.2 * t)) * lift q.2.1 x y + Complex.exp (Complex.I * ((-q.2.2 : ℂ) * t)) * (lift q.2.1)ᴴ x y) := by
    intro t
    have s : star (Complex.exp (Complex.I * ((q.2.2 : ℂ) * t))) = Complex.exp (Complex.I * ((-q.2.2 : ℂ) * t)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
    rw [← s]; rfl
  rw [funext e]
  have d := congrFun (congrFun (lift_diff q.2.1) x) y
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at d
  refine ((((E q.2.2).mul_const (lift q.2.1 x y)).fun_add ((E (-q.2.2)).mul_const ((lift q.2.1)ᴴ x y))).const_mul (Complex.I * (Real.sin q.1 : ℂ)) |>.const_add _).congr_deriv ?_
  linear_combination (Complex.I * Real.sin q.1 * (Complex.I * q.2.2)) * d + (Complex.I * Real.sin q.1 * q.2.2 * (∑ i, (q.2.1 i : ℂ) • alpha8 i) x y) * Complex.I_mul_I

theorem pass_rest (l : List Step) : pass l 0 *ᵥ probe = Complex.exp (Complex.I * (total l fun _ => 1 : ℝ)) • probe :=
  pass_sign l 0 _ fun q _ => by simp

/-- **The first change of a pass.** -/
theorem pass_deriv (l : List Step) (x : Sites) : HasDerivAt (fun t => (pass l t *ᵥ probe) x) ((∑ i, change l i • alpha8 i *ᵥ probe) x) 0 := by
  induction l generalizing x with
  | nil => simpa [pass, change] using hasDerivAt_const (0 : ℝ) (probe x)
  | cons q l ih =>
    have e : (fun t => (pass (q :: l) t *ᵥ probe) x) = fun t => ∑ y, fac q t x y * (pass l t *ᵥ probe) y := by
      funext t
      change ((fac q t * pass l t) *ᵥ probe) x = _
      rw [← mulVec_mulVec]; rfl
    rw [e]
    refine (HasDerivAt.fun_sum fun y _ => (fac_deriv q x y).fun_mul (ih y)).congr_deriv ?_
    rw [pass_rest, Finset.sum_add_distrib]
    have r : fac q 0 = (Real.cos q.1 : ℂ) • 1 + (Complex.I * Real.sin q.1) • WallCoin.beta8 := by
      unfold fac RootLinkSymbol.matrix
      rw [← lift_sum q.2.1]; simp
    have A : ∑ y, fac q 0 x y * (∑ i, change l i • alpha8 i *ᵥ probe) y = Complex.exp (-(Complex.I * q.1)) * (∑ i, change l i • alpha8 i *ᵥ probe) x := by
      change (fac q 0 *ᵥ (∑ i, change l i • alpha8 i *ᵥ probe)) x = _
      have b : WallCoin.beta8 *ᵥ (∑ i, change l i • alpha8 i *ᵥ probe) = -(∑ i, change l i • alpha8 i *ᵥ probe) := by
        rw [mulVec_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, beta_alpha, smul_neg]
      rw [r, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, b, show -(Complex.I * (q.1 : ℂ)) = (-(q.1 : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have B : ∑ y, -(Complex.I * Real.sin q.1 * q.2.2) * (∑ i, (q.2.1 i : ℂ) • alpha8 i) x y * (Complex.exp (Complex.I * (total l fun _ => 1 : ℝ)) • probe) y =
        ∑ i, (-(Complex.I * Real.sin q.1 * q.2.2 * q.2.1 i) * Complex.exp (Complex.I * (total l fun _ => 1 : ℝ))) * (alpha8 i *ᵥ probe) x := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    rw [A, B]
    simp only [change, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]

/-! ## The law -/

/-- An on-site unitary at the end changes no reach. -/
theorem coin_no_reach {U : ℝ → Matrix Sites Sites ℂ} (Q R : Matrix Sites Sites ℂ) (h : Q * R = 1) (hU : Reach fun t => U t * Q) : Reach U := by
  obtain ⟨A, B, C, e⟩ := hU
  simp only [E8Action.OneHop.line] at e
  refine ⟨A * R, B * R, C * R, fun t => ?_⟩
  have := congrArg (· * R) (e t)
  unfold E8Action.OneHop.line
  simpa only [mul_assoc, h, mul_one, add_mul, smul_mul_assoc] using this

/-- The angle of the factors with a step along the axis. -/
def moving (l : List Step) : ℝ := (l.map fun q => if q.2.2 = 0 then 0 else q.1).sum

/-- **The law of reach one.** -/
theorem one_hop_law (l : List Step) (h : Good l) (hU : Reach (pass l)) : Real.sin (moving l) ^ 2 = ∑ i, ‖change l i‖ ^ 2 := by
  obtain ⟨A, B, C, e⟩ := hU
  simp only [E8Action.OneHop.line] at e
  set a := A *ᵥ probe
  set b := B *ᵥ probe
  set c := C *ᵥ probe
  have f (t : ℝ) : pass l t *ᵥ probe = Complex.exp (Complex.I * t) • a + b + Complex.exp (-(Complex.I * t)) • c := by
    rw [e, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
  have half : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have half' : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, half, Complex.inv_I]
  have piE : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
  have piE' : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by rw [Complex.exp_neg, piE]; norm_num
  have n (t : ℝ) : nsq (Complex.exp (Complex.I * t) • a + b + Complex.exp (-(Complex.I * t)) • c) = nsq probe := by rw [← f]; exact nsq_kept _ (pass_unitary l h t) _
  have n0 := n 0
  have n1 := n Real.pi
  have n2 := n (Real.pi / 2)
  have n3 := n (-(Real.pi / 2))
  rw [half, half'] at n2
  rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring, neg_neg, half, half'] at n3
  rw [piE, piE'] at n1
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at n0
  have key : nsq (a + c) = nsq (a - c) := by
    have p : nsq ((1 : ℂ) • a + b + (1 : ℂ) • c) + nsq ((-1 : ℂ) • a + b + (-1 : ℂ) • c) - nsq (Complex.I • a + b + (-Complex.I) • c) - nsq (-Complex.I • a + b + Complex.I • c) =
        2 * (nsq (a + c) - nsq (a - c)) := by
      simp only [nsq, dotProduct, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    rw [n0, n1, n2, n3] at p; linarith
  have d : Complex.I • (a - c) = ∑ i, change l i • alpha8 i *ᵥ probe := by
    funext x
    refine HasDerivAt.unique ?_ (pass_deriv l x)
    have E (m : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (m * t)) m 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul m).cexp
      simpa using this
    have g : (fun t => (pass l t *ᵥ probe) x) = fun t : ℝ => Complex.exp (Complex.I * t) * a x + b x + Complex.exp (-Complex.I * t) * c x := by
      funext t; rw [f]; simp
    rw [g]
    refine ((((E Complex.I).mul_const (a x)).add_const (b x)).fun_add ((E (-Complex.I)).mul_const (c x))).congr_deriv ?_
    simp; ring
  have s : a + c = ((Complex.exp (Complex.I * (total l fun _ => 1 : ℝ)) - Complex.exp (Complex.I * (total l fun q => if q.2.2 = 0 then 1 else -1 : ℝ))) / 2) • probe := by
    have u := f 0
    have v := f Real.pi
    rw [pass_rest] at u
    rw [pass_sign l Real.pi (fun q => if q.2.2 = 0 then 1 else -1) (fun q hq => by
      rcases (h q hq).2.2 with z | z | z <;> simp [z, piE, piE'])] at v
    rw [piE, piE'] at v
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at u
    rw [sub_div, sub_smul]
    funext x
    have u' := congrFun u x
    have v' := congrFun v x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at u' v' ⊢
    linear_combination (-(1 / 2 : ℂ)) * u' + (1 / 2 : ℂ) * v'
  have left : nsq (Complex.I • (a - c)) = nsq (a - c) := by
    simp only [nsq, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have diff : (total l fun _ => 1) - (total l fun q => if q.2.2 = 0 then 1 else -1) = 2 * moving l := by
    unfold total moving
    clear * -
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> linarith
  rw [d, nsq_moves, ← key, s, nsq_probe] at left
  simp only [Complex.normSq_eq_norm_sq] at left
  have w (x y : ℝ) : ‖(Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) / 2‖ ^ 2 = Real.sin ((x - y) / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_sq_eq_half_sub, show 2 * ((x - y) / 2) = x - y by ring, Real.cos_sub, Complex.normSq_div]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  rw [w, diff, mul_div_cancel_left₀ _ two_ne_zero] at left
  linarith

/-! ## The 24 roots -/

/-- A root as a step along the axis `j`. -/
def stepOf (j : Fin 3) (τ : ℝ) (r : AlignedRootWalk.Root) : Step := (-(fixedRates (rootKind r) * τ), direction r, displacement r j)

theorem factor_is (j : Fin 3) (τ t : ℝ) (r : AlignedRootWalk.Root) : RootTick.factor fixedRates (Pi.single j t) (2 * τ) r = fac (stepOf j τ r) t := by
  have c : character (rootKind r, displacement r) (Pi.single j t) = Complex.exp (Complex.I * (displacement r j * t)) := by
    have p : datumPhase (rootKind r, displacement r) (Pi.single j t) = displacement r j * t := by
      unfold datumPhase; rw [Finset.sum_eq_single j] <;> simp +contextual
    unfold character
    rw [p, show Complex.I * ((displacement r j : ℂ) * t) = ((displacement r j * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have q : RootTick.symbol (Pi.single j t) r * RootTick.symbol (Pi.single j t) r = 1 := by
    unfold RootTick.symbol
    rw [c]; exact (RootLinkSymbol.square _ (link_relations r).1 _ (unit_exp _ _)).trans (link_relations r).2
  unfold RootTick.factor ConfinedCarrier.axisStep
  rw [q, sub_self, add_zero]
  unfold RootTick.symbol
  rw [c, show RootTick.angle fixedRates (2 * τ) r = -(fixedRates (rootKind r) * τ) by unfold RootTick.angle; ring]
  rfl

theorem good_roots (j : Fin 3) (τ : ℝ) (l : List AlignedRootWalk.Root) : Good (l.map (stepOf j τ)) := by
  intro q hq
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
  refine ⟨(link_relations r).1, (link_relations r).2, ?_⟩
  have z : ∀ (j : Fin 3) (r : AlignedRootWalk.Root), displacement r j = 0 ∨ displacement r j = 1 ∨ displacement r j = -1 := by decide +kernel
  exact z j r

theorem over_data (f : Datum → ℝ) {l : List AlignedRootWalk.Root} (h : l.Perm order) :
    (l.map fun r => f (rootKind r, displacement r)).sum = (rootData.map f).sum := by
  rw [(h.map _).sum_eq, ← root_data, List.map_map]; rfl

theorem moving_sum (j : Fin 3) (τ : ℝ) {l : List AlignedRootWalk.Root} (h : l.Perm order) : moving (l.map (stepOf j τ)) = -((1 + 2 * √2) / 3 * τ) := by
  unfold moving
  rw [List.map_map]
  refine (over_data (fun d => if d.2 j = 0 then 0 else -(fixedRates d.1 * τ)) h).trans ?_
  fin_cases j <;> simp [rootData, fixedRates] <;> ring

theorem speed_sum (j i : Fin 3) {τ : ℝ} (hτ : 0 ≤ τ) {l : List AlignedRootWalk.Root} (h : l.Perm order) :
    ((l.map (stepOf j τ)).map fun q => |q.1| * |(q.2.2 : ℝ)| * |q.2.1 i|).sum = if i = j then τ else τ / 3 := by
  rw [List.map_map]
  refine Eq.trans ?_ ((over_data (fun d => |-(fixedRates d.1 * τ)| * |(d.2 j : ℝ)| * |(d.2 i : ℝ) / datumLength d|) h).trans ?_)
  · congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp, stepOf, direction, length, datumLength, lengthSq]
    split_ifs <;> simp
  · have s : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have s0 : |√2| = √2 := abs_of_nonneg (by positivity)
    fin_cases j <;> fin_cases i <;> simp [rootData, fixedRates, datumLength, abs_mul, abs_of_nonneg hτ, s0, div_eq_mul_inv] <;>
      first | linear_combination (8 * τ / 12) * s | linear_combination (4 * τ / 12) * s

/-- **No order of the roots has reach one.** -/
theorem no_order_one_hop (l : List AlignedRootWalk.Root) (h : l.Perm order) (j : Fin 3) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (Q R : Matrix Sites Sites ℂ) (hQ : Q * R = 1) :
    ¬ Reach fun t => (l.map (RootTick.factor fixedRates (Pi.single j t) (2 * τ))).prod * Q := by
  intro H
  have H' := coin_no_reach Q R hQ H
  have e : (fun t => (l.map (RootTick.factor fixedRates (Pi.single j t) (2 * τ))).prod) = pass (l.map (stepOf j τ)) := by
    funext t; unfold pass; rw [List.map_map]; congr 1; exact List.map_congr_left fun r _ => factor_is j τ t r
  rw [e] at H'
  have L := one_hop_law _ (good_roots j τ l) H'
  rw [moving_sum j τ h, Real.sin_neg, neg_sq] at L
  have b (i) : ‖change (l.map (stepOf j τ)) i‖ ^ 2 ≤ (if i = j then τ else τ / 3) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((change_le _ i).trans_eq (speed_sum j i h0.le h)) 2
  have S : ∑ i, ‖change (l.map (stepOf j τ)) i‖ ^ 2 ≤ 11 / 9 * τ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => b i).trans_eq ?_
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have r1 : (1.41 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  have r2 : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt] <;> norm_num
  set x := (1 + 2 * √2) / 3 * τ with hx
  have x0 : 0 < x := by positivity
  have x1 : 1.27 * τ ≤ x := by rw [hx]; nlinarith
  have x2 : x ≤ 0.64 := by rw [hx]; nlinarith
  have s := Real.sin_gt_sub_cube x0
  have s' : 0.89 * x ≤ Real.sin x := by nlinarith [mul_pos x0 x0, mul_nonneg x0.le (mul_nonneg (sub_nonneg.2 x2) (by linarith : 0 ≤ 0.64 + x))]
  have s2 : (0.89 * (1.27 * τ)) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) s') 2
  nlinarith [mul_pos h0 h0]

/-- **The exact pass at the record tick reaches further than one hop.** -/
theorem tick_not_one_hop (m0 : ℝ) (j : Fin 3) : ¬ Reach fun t => RefreshCost.serialTick m0 (Pi.single j t) E8Substrate.ClockScale.recordTick.electronUnits := by
  have e : (0 : ℝ) < E8Substrate.ClockScale.recordTick.electronUnits ∧ E8Substrate.ClockScale.recordTick.electronUnits ≤ 1 / 2 := by
    have p := E8Substrate.ClockScale.recordTick.positive
    have q := Timeline.beat_per_refresh
    rw [E8Substrate.E8Values.Delta_eq] at q
    push_cast at q
    exact ⟨p, by linarith⟩
  refine no_order_one_hop order (List.Perm.refl _) j e.1 e.2 _ (Execution.ModeRecord.modeUpdate (onsite m0) (-E8Substrate.ClockScale.recordTick.electronUnits)) ?_
  unfold Execution.ModeRecord.modeUpdate
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (onsite m0)).smul_left _ |>.smul_right _), ← add_smul]
  simp

/-! ## Stages -/

/-- A root and its opposite have one line. -/
def line (r : AlignedRootWalk.Root) : Finset (Fin 3 → ℤ) := {displacement r, -displacement r}

/-- **A root and its opposite make one factor.** -/
theorem pair_merge (k : Fin 3 → ℝ) {r s : AlignedRootWalk.Root} (h : displacement s = -displacement r) (hl : direction s = -direction r) : RootTick.symbol k s = RootTick.symbol k r := by
  have e : link s = (link r)ᴴ := by
    rw [link, link, fromBlocks_conjTranspose]
    unfold coefficient
    rw [hl, along_formula, along_formula]
    simp only [conjTranspose_add, conjTranspose_smul, beta_hermitian.eq, (PinAction.spatial_hermitian _).eq, conjTranspose_zero, RCLike.star_def, map_div₀, map_one, Complex.conj_I, map_ofNat]
    have : PinAction.spatial (-direction r) = -PinAction.spatial (direction r) := by unfold PinAction.spatial; simp [Finset.sum_neg_distrib]
    rw [this]; congr 1 <;> module
  have c : character (rootKind s, displacement s) k = star (character (rootKind r, displacement r) k) := by
    have p : datumPhase (rootKind s, displacement s) k = -datumPhase (rootKind r, displacement r) k := by unfold datumPhase; simp [h, Finset.sum_neg_distrib]
    unfold character
    rw [p, Real.cos_neg, Real.sin_neg, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  unfold RootTick.symbol RootLinkSymbol.matrix
  rw [e, c, star_star, conjTranspose_conjTranspose, add_comm]

/-- **The order of the repo is 20 factors of one step.** -/
theorem lines_in_order : ((order.map line).destutter (· ≠ ·)).length = 20 := by decide +kernel

/-- Two passes of 20 stages fit in a refresh, and not three. -/
theorem stages_fit (k : ℕ) : k * 20 ≤ E8Substrate.E8Values.Delta ↔ k ≤ 2 := by rw [E8Substrate.E8Values.Delta_eq]; omega

end ParticleSubstrate.PassReach
