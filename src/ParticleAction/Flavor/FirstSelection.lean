import ParticleAction.WireSchedule
import E8Action.ControllerHamiltonian
import E8Action.PersistenceSelection

/-! Selection at the first transfer. Price bounds and the service
requirement are explicit hypotheses, independent of channel naming. -/
noncomputable section
namespace ParticleAction.Flavor.FirstSelection
open E8Action E8Constants.PacketGaugeActions WireSchedule Finset
variable {n : ℕ}

/-- A marked export contributes no certified visit flag. -/
theorem export_tie (b : Bool) (c : Channels) (s t : Schedule n)
    (pol : s.1 = t.1) (same : ∀ e, e ≠ .recordExport → paid s e = paid t e) :
    paidVisitFlagSubtotal b c s = paidVisitFlagSubtotal b c t := by
  unfold paidVisitFlagSubtotal
  apply sum_congr rfl
  intro e _
  by_cases h : e = .recordExport
  · subst e
    simp [visitFlag]
  · rw [pol, same e h]

/-- Identifiability test only. Even with a prescribed lower bound on
unpriced work, the free remainder permits any admitted winner. -/
theorem free_remainder (p : Premises n) (b : Bool) (c : Channels)
    (floor : Channels → Schedule n → ℝ) (w : Schedule n) (hw : w ∈ family p) :
    ∃ r : Channels → Schedule n → ℝ, (∀ x s, floor x s ≤ r x s) ∧
      ∀ s, s ∈ minima p (scheduleCostWithRemainder b r c) ↔ s = w := by
  classical
  let base := scheduleCostWithRemainder b floor
  let r := fun x s => floor x s +
    (if s = w then 0 else |base x w - base x s| + 1)
  have cheaper (s : Schedule n) (h : s ≠ w) :
      scheduleCostWithRemainder b r c w < scheduleCostWithRemainder b r c s := by
    have ht := le_abs_self (base c w - base c s)
    simp only [r, scheduleCostWithRemainder, ite_eq_right h, ↓reduceIte, add_zero]
    unfold base scheduleCostWithRemainder at ht ⊢
    linarith
  refine ⟨r, ?_, ?_⟩
  · intro x s
    unfold r
    split <;> simp
    positivity
  · intro s
    rw [mem_minima]
    constructor
    · intro h
      by_contra e
      exact (cheaper s e).not_ge (h.2 w hw)
    · rintro rfl
      refine ⟨hw, fun t _ => ?_⟩
      by_cases e : t = s
      · rw [e]
      · exact (cheaper t e).le

/-- Local replacement is necessary and sufficient in the finite family.
Good describes the residual, not the export annotation. -/
theorem clean_iff (p : Premises n) (cost : Schedule n → ℝ) (Good : Schedule n → Prop) :
    (∀ s ∈ minima p cost, Good s) ↔
      ∀ s ∈ family p, ¬ Good s → ∃ t ∈ family p, Good t ∧ cost t < cost s := by
  constructor
  · intro h s hs bad
    obtain ⟨t,ht⟩ := minima_nonempty p cost ⟨s,hs⟩
    have m := (mem_minima p cost t).mp ht
    refine ⟨t,m.1,h t ht,lt_of_le_of_ne (m.2 s hs) ?_⟩
    exact fun e => bad (h s (tied_minimum p cost ht hs e.symm))
  · intro h s hs
    have m := (mem_minima p cost s).mp hs
    by_contra bad
    obtain ⟨t,ht,_,lt⟩ := h s m.1 bad
    exact lt.not_ge (m.2 t ht)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Squared amplitude in the unwanted port of the inverse real splitter.
r and t are the stay/change amplitudes in the comparison frame. -/
theorem return_loss (r t : ℝ) (u v : ι → ℂ) :
    CommonResponse.nsq (((r*t : ℝ) : ℂ) • (v-u)) =
      4 * r^2 * t^2 * CommonResponse.linkFlag 1 u v := by
  rw [ControllerHamiltonian.nsq_smul, Complex.normSq_ofReal, CommonResponse.linkFlag,
    Matrix.one_mulVec]
  ring

theorem flag_properties (u v : ι → ℂ) :
    0 ≤ CommonResponse.linkFlag 1 u v ∧ (CommonResponse.linkFlag 1 u v = 0 ↔ v = u) := by
  rw [CommonResponse.linkFlag, Matrix.one_mulVec, LinkExpansion.nsq_eq]
  have hp (i : ι) : 0 ≤ Complex.normSq ((v-u) i) := Complex.normSq_nonneg _
  refine ⟨div_nonneg (sum_nonneg fun i _ => hp i) (by norm_num), ?_⟩
  constructor
  · intro e
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp
      (show ∑ i, Complex.normSq ((v-u) i) = 0 by linarith)
    funext i
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (h i (mem_univ i)))
  · rintro rfl
    simp

/-- Excess changed-event Toll under a fixed service floor. -/
theorem excess (a : Fin 14 → ℝ) (m : ℝ) :
    (∑ i, a i ^ 2) - 14*m^2 =
      (∑ i, (a i-m)^2) + 2*m*((∑ i, a i)-14*m) := by
  have h (i : Fin 14) : (a i-m)^2 = a i^2 - (2*m)*a i + m^2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Joint conditional selection. The witness meets the clean uniform
budget. Every candidate books equal marginal change prices and a return
test on the chosen channel. Extra work can only increase its cost above
the common floor. No symmetric-share or chronological premise is used. -/
theorem selected_return {X : Type} (F : Set X) (cost : X → ℝ)
    (a : X → Fin 14 → ℝ) (u v : X → ι → ℂ) (i : Fin 14)
    (m price toll base β : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hp : 0 < price) (ht : 0 < toll) (hb : 0 < β)
    (load : ∀ x ∈ F, 14*m ≤ ∑ j, a x j)
    (bounded : ∀ x ∈ F, a x i ^ 2 ≤ 1)
    (bill : ∀ x ∈ F, base + price * (∑ j, a x j ^ 2) +
      toll * (4 * (1-a x i ^ 2) * a x i ^ 2) * CommonResponse.linkFlag 1 (u x) (v x) ≤ cost x)
    (w : X) (hw : w ∈ F) (fit : cost w ≤ base + price * (14*m^2))
    (s : X) (hs : s ∈ F)
    (best : ∀ x ∈ F, Real.exp (-β * cost x) ≤ Real.exp (-β * cost s)) :
    (∀ j, a s j = m) ∧ v s = u s := by
  have hsCost := (PersistenceSelection.survival_strictAnti β hb).le_iff_ge.mp (best w hw)
  have budget := (bill s hs).trans (hsCost.trans fit)
  obtain ⟨flag,eq⟩ := flag_properties (u s) (v s)
  have hbound := sub_nonneg.mpr (bounded s hs)
  have loss : 0 ≤ toll * (4 * (1-a s i ^ 2) * a s i ^ 2) *
      CommonResponse.linkFlag 1 (u s) (v s) := by positivity
  have cap : (∑ j, a s j ^ 2) ≤ 14*m^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have extra := mul_nonneg (show 0 ≤ 2*m by positivity) (sub_nonneg.mpr (load s hs))
  have sq : (∑ j, (a s j-m)^2) = 0 := by
    apply le_antisymm
    · linarith [excess (a s) m]
    · exact sum_nonneg fun _ _ => sq_nonneg _
  have same (j : Fin 14) : a s j = m := by
    have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a s j-m))).mp sq j (mem_univ j)
    nlinarith
  refine ⟨same,eq.mp ?_⟩
  have sum_eq : (∑ j, a s j ^ 2) = 14*m^2 := by simp [same]
  rw [sum_eq, same i] at budget
  have hpos : 0 < 1-m^2 := by nlinarith
  by_contra ne
  have f := lt_of_le_of_ne flag (Ne.symm ne)
  have pos : 0 < toll * (4 * (1-m^2) * m^2) * CommonResponse.linkFlag 1 (u s) (v s) := by
    positivity
  linarith

end ParticleAction.Flavor.FirstSelection
