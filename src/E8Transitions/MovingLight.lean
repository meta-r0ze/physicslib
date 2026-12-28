import E8Transitions.LightMatter
import E8Transitions.OpenRoom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# An open interval of outgoing pairs

Use the transverse light normalization in silent_light.py, so frequency
squared is 64 times the triangle stiffness eigenvalue. The continuous
momentum here belongs to the infinite axis. Each momentum has its own
resonant light frequency. After the event use OpenRoom's free propagation.
-/
noncomputable section
namespace E8Transitions.MovingLight
open E8Action ConcreteFermion RootHop SilentPair OpenRoom LightMatter Matrix Filter Topology Set

def incident (m q : ℝ) := 2 * Real.arccos (1 - square m q / 256)

theorem resonance {m q : ℝ} (hm : 0 < m) (small : square m q < 256) :
    0 < incident m q ∧ incident m q < Real.pi ∧
    omega m q ^ 2 = 64 * (4 * (1 - Real.cos (incident m q / 2))) := by
  have s := square_pos hm q
  have a : 0 < 1 - square m q / 256 := by linarith
  have b : 1 - square m q / 256 < 1 := by linarith
  refine ⟨mul_pos two_pos (Real.arccos_pos.mpr b), ?_, ?_⟩
  · unfold incident
    linarith [Real.arccos_lt_pi_div_two.mpr a]
  · rw [axis_rate, Real.sq_sqrt s.le, incident, mul_div_cancel_left₀ _ two_ne_zero,
        Real.cos_arccos (by linarith) b.le]
    ring

theorem above {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (hp : q < Real.pi) :
    m < omega m q := by
  have c : Real.cos q < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le hq
  rw [axis_rate, Real.lt_sqrt hm.le]
  unfold square
  nlinarith [sq_nonneg (Real.sin q), sq_nonneg (1 - Real.cos q)]

/-- Twice the rate times the positive and negative spectral projectors.
Keeping the common factor avoids normalizing an individual spin frame. -/
def band (m q s : ℝ) : Spin := (omega m q : ℂ) • 1 + (s : ℂ) • H m q

theorem band_rate (m q : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    H m q * band m q s = ((s * omega m q : ℝ) : ℂ) • band m q s := by
  have h : H m q * H m q = (omega m q : ℂ)^2 • (1 : Spin) := by
    simpa [H, omega] using rate_square (motion 1 (K q)) (lift 1 m (K q))
  unfold band
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, h]
  rcases hs with rfl|rfl <;> push_cast <;> module

/-- A single spin channel of the on-shell outgoing packet. -/
def channel (m q : ℝ) : ℂ :=
  (band m q 1 * transition m q (incident m q) 0 0 * band m q (-1)) 0 0

theorem seed {m : ℝ} (hm : 0 < m) (small : m < Real.pi) : channel m 0 ≠ 0 := by
  have sm : square m 0 < 256 := by
    simp [square]; nlinarith [Real.pi_lt_four]
  obtain ⟨a,b,_⟩ := resonance hm sm
  have p := positive hm a b
  have e : omega m 0 = m := by simp [axis_rate, square, Real.sqrt_sq hm.le]
  have z : K 0 = 0 := by funext i; fin_cases i <;> rfl
  have h : H m 0 = (m : ℂ) • beta := by rw [axis_H, z]; simp [lift]
  rw [channel, at_rest, formula]
  generalize 2 * A (incident m 0) ^ 2 * (4 * Real.sqrt 2 * Real.sin (incident m 0)) /
    omega m (incident m 0) ^ 2 = B at p ⊢
  simp only [band, e, h, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [beta, gamma]
  exact ⟨⟨hm.ne',p.ne'⟩,hm.ne'⟩

private def Regular (F : ℝ → Spin) : Prop := ∀ i j, ContDiffAt ℝ 1 (fun x => F x i j) 0

private theorem Regular.mul {F G : ℝ → Spin} (a : Regular F) (b : Regular G) :
    Regular (fun x => F x * G x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun u _ => (a i u).mul (b u j)

private theorem Regular.add {F G : ℝ → Spin} (a : Regular F) (b : Regular G) :
    Regular (fun x => F x + G x) :=
  fun i j => (a i j).add (b i j)

private theorem Regular.scale {F : ℝ → Spin} {g : ℝ → ℂ}
    (a : Regular F) (b : ContDiffAt ℝ 1 g 0) :
    Regular (fun x => g x • F x) :=
  fun i j => b.mul (a i j)

private theorem reg (M : Spin) : Regular (fun _ => M) := fun _ _ => contDiffAt_const

private theorem cast {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) :
    ContDiffAt ℝ 1 (fun x => (f x : ℂ)) 0 :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp 0 h

private theorem smoothH (m : ℝ) {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) :
    Regular (fun x => H m (f x)) := by
  have l (q : ℝ) : lift 1 m (K q) = m + 8 * (1 - Real.cos q) := by
    simp [lift, K, SilentLight.six, Fin.sum_univ_succ]; ring
  simp only [axis_H, l]
  apply Regular.add
  · apply (reg _).scale; apply cast; fun_prop
  · apply (reg _).scale; apply cast; fun_prop

private theorem smoothE {m : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) :
    ContDiffAt ℝ 1 (fun x => omega m (f x)) 0 := by
  simp only [axis_rate]
  exact ContDiffAt.sqrt (by unfold square; fun_prop) (square_pos hm _).ne'

private theorem smoothMid {m : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) :
    Regular (fun x => middle m (f x)) := by
  apply (smoothH m h).scale
  have n : (omega m (f 0) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < omega m (f 0) by rw [axis_rate]; exact Real.sqrt_pos.2 (square_pos hm _)).ne'
  exact (((cast (smoothE hm h)).pow 2).inv (pow_ne_zero _ n)).neg

private theorem smoothV {p : Fin 3} (hp : p = 1 ∨ p = 2)
    {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) : Regular (fun x => vertex p (f x)) := by
  have eq (x : ℝ) : vertex p (f x) = -(A (f x) : ℂ) • alpha p := by
    rcases hp with rfl|rfl
    · exact (transverse _).1
    · exact (transverse _).2
  simp only [eq]
  apply (reg _).scale
  apply ContDiffAt.neg
  apply cast
  unfold A
  fun_prop

theorem smooth_channel {m : ℝ} (hm : 0 < m) (small : m < Real.pi) :
    ContDiffAt ℝ 1 (channel m) 0 := by
  have sm : square m 0 < 256 := by
    simp [square]; nlinarith [Real.pi_lt_four]
  have sp := square_pos hm 0
  have k : ContDiffAt ℝ 1 (incident m) 0 := by
    unfold incident
    refine contDiffAt_const.mul ?_
    apply (Real.contDiffAt_arccos (x := 1 - square m 0 / 256)
      (by linarith) (by linarith)).comp 0 (f := fun q => 1 - square m q / 256)
    unfold square; fun_prop
  have b (s : ℝ) : Regular (fun q => band m q s) :=
    ((reg 1).scale (cast (smoothE hm contDiffAt_id))).add
      ((smoothH m contDiffAt_id).scale contDiffAt_const)
  have t : Regular (fun q => transition m q (incident m q) 0 0) := by
    simp [transition, absorb, no_contact]
    have plus : ContDiffAt ℝ 1 (fun q => 2*q+incident m q) 0 := by fun_prop
    have minus : ContDiffAt ℝ 1 (fun q => 2*q-incident m q) 0 := by fun_prop
    exact (((smoothV (Or.inr rfl) plus).mul (smoothMid hm (contDiffAt_id.add k))).mul
      (smoothV (Or.inl rfl) plus)).add
      (((smoothV (Or.inl rfl) minus).mul (smoothMid hm (contDiffAt_id.sub k))).mul
      (smoothV (Or.inr rfl) minus))
  exact (((b 1).mul t).mul (b (-1))) 0 0

/-- The incident spectrum is a smooth envelope on the resonant family.
The outgoing weight retains the actual projected transition coefficient. -/
def packet (m : ℝ) (f : ℝ → ℝ) (q : ℝ) : ℂ := (f q : ℂ) * channel m q

theorem moving_parts {m : ℝ} (hm : 0 < m) (small : m < Real.pi) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0 < a ∧ a < b ∧ b < Real.pi ∧ ContDiff ℝ 1 f ∧
      (∀ q ∈ Icc a b, channel m q ≠ 0 ∧ m < omega m q ∧ omega m q < Real.pi ∧
        0 < incident m q ∧ incident m q < Real.pi ∧
        omega m q ^ 2 = 64 * (4 * (1 - Real.cos (incident m q / 2)))) ∧
      (∃ q ∈ Ioo a b, packet m f q ≠ 0) ∧
      ∀ x : ℝ, Summable (fun n => ‖apart m a b (packet m f) x n‖ ^ 2) ∧
        Tendsto (fun N => ∑' n, ‖apart m a b (packet m f) x (n+N)‖ ^ 2) atTop (𝓝 0) := by
  have s := smooth_channel hm small
  have e : omega m 0 = m := by simp [axis_rate, square, Real.sqrt_sq hm.le]
  have o : ContinuousAt (omega m) 0 := (rate_deriv hm 0).continuousAt
  have good : ∀ᶠ q in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (channel m) q ∧ channel m q ≠ 0 ∧
      omega m q < Real.pi ∧ q < Real.pi := by
    exact (s.eventually (by simp)).and ((s.continuousAt.eventually_ne (seed hm small)).and
      ((o.eventually (gt_mem_nhds (show omega m 0 < Real.pi by rwa [e]))).and
      (gt_mem_nhds Real.pi_pos)))
  obtain ⟨δ, d, hδ⟩ := Metric.eventually_nhds_iff.mp good
  let a := δ/4
  let b := δ/2
  let c := (a+b)/2
  have ha : 0 < a := by unfold a; linarith
  have hab : a < b := by unfold a b; linarith
  have hc : c ∈ Ioo a b := by unfold c; constructor <;> linarith
  have ok (q : ℝ) (hq : q ∈ Icc a b) := hδ (y := q) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha.trans_le hq.1)]
    exact hq.2.trans_lt (show b < δ by unfold b; linarith))
  have hb := (ok b (right_mem_Icc.mpr hab.le)).2.2.2
  obtain ⟨f, sup, _, sm, _, one⟩ := exists_contDiff_tsupport_subset (n := 1) (isOpen_Ioo.mem_nhds hc)
  have smooth : ContDiff ℝ 1 (packet m f) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases h : q ∈ tsupport f
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q sm.contDiffAt).mul
        (ok q (Ioo_subset_Icc_self (sup h))).1
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
      simp [packet, image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from hy)]
  have ga : f a = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl a (sup h).1
  have gb : f b = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl b (sup h).2
  refine ⟨a,b,f,ha,hab,hb,sm,?_,⟨c,hc,?_⟩,parts hm ha hab.le hb smooth
    (by simp [packet,ga]) (by simp [packet,gb])⟩
  · intro q h
    obtain ⟨_,_,lo,hi⟩ := ok q h
    refine ⟨(ok q h).2.1,above hm (ha.trans_le h.1) hi,lo,resonance hm ?_⟩
    rw [axis_rate] at lo
    nlinarith [Real.sq_sqrt (square_pos hm q).le, Real.sqrt_nonneg (square m q), Real.pi_lt_four]
  · simpa [packet, one] using (ok c (Ioo_subset_Icc_self hc)).2.1

end E8Transitions.MovingLight
