import E8Substrate.ScheduleReconstruction
import E8Substrate.PhysicalBridge
import E8Substrate.PersistenceMaximin
import E8Substrate.MainTheorem
import PersistenceMechanics.RepresentationLimits

/-! ## What Economy selects at fixed exposure

The hazard law ranks geometric candidates. Using its winner requires
actual survival selection. Register hazard and clock chart storage are
different comparisons and have different competitors. -/
namespace E8Substrate
open ImpedanceTerms
namespace Vacuum

/-- It suffices to survive at least as well as the geometric E8
witness. The same multiplicative law must cover every rank. -/
theorem economical_of_survival {s : Substrate} (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n)
    (hmul : ∀ m n, F (m+n) = F m * F n) (h1 : F 1 < 1)
    (hw : F e8.n ≤ F s.n) : Economical s := by
  intro t ht
  apply le_trans _ (e8_economical_of_hazard F hpos hmul h1 t ht)
  by_contra! h
  rw [survival_geometric F hpos hmul, survival_geometric F hpos hmul s.n] at hw
  exact (survival_dilutes (hpos 1) h1 h).not_ge hw

end Vacuum

/-- The hazard route to the existing Main theorem, including its
Derived.parameters_forced conclusion. No least-rank input is needed. -/
theorem Main.from_survival {s : Vacuum.Substrate} {Δ : ℕ} {q : Fin 5} {S : ClosedSurface}
    (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n) (hmul : ∀ m n, F (m+n) = F m * F n)
    (h1 : F 1 < 1) (hw : F Vacuum.e8.n ≤ F s.n)
    (h : Vacuum.Geometric s) (hs : Vacuum.SectorPostulates s)
    (hc : Vacuum.ClockPostulates s Δ) (hg : Derived.SignaturePostulate q)
    (hb : Derived.BoundaryPostulate S) :
    ClaimBoundary.IsE8 s.A ∧ Δ = 43 ∧ Derived.derived s Δ q S = baseline ∧
    impedance (Derived.derived s Δ q S) = geometricIndex := by
  obtain ⟨ha, -, hd, hp, -⟩ := Main.persistence_selects h
    (Vacuum.economical_of_survival F hpos hmul h1 hw) hs hc hg hb
  exact ⟨ha,hd,hp,by rw [hp]; exact rfl⟩

namespace Clock
open PersistenceMechanics.ReversibleEncoding

/-- PM-1 R3 and the class-number appendix, on the fibre of a fixed
discriminant. One available metadata level suffices for this implication.
It is enough that the *used* signatures coincide on the fibre, even if
the ambient alphabet is larger. Recovery ranges over all positive forms
in the fibre, not merely the charts used by one fixed implementation. -/
theorem unique_of_chart_recovery {D : ℤ} {M : Type*}
    (hex : ∃ f : Form, f.PosDef ∧ f.disc = D) (read : Form → M)
    (one : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = D → g.disc = D →
      read f = read g)
    (recover : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = D → g.disc = D →
      read f = read g → Equiv f g) : UniqueClock D :=
  ⟨hex, fun f g hf hg df dg => recover f g hf hg df dg (one f g hf hg df dg)⟩

/-- One metadata level and reconstructible gaps select the existing
period without a storage price or a comparison between rival clocks. -/
theorem period_of_one_level {Δ : ℕ} {M : Type*} [Subsingleton M]
    (h : ScheduleReconstruction.Reconstructible 32 Δ)
    (hex : ∃ f : Form, f.PosDef ∧ f.disc = -(Δ : ℤ)) (read : Form → M)
    (recover : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = -(Δ : ℤ) →
      g.disc = -(Δ : ℤ) → read f = read g → Equiv f g) : Δ = 43 :=
  ScheduleReconstruction.schedule_selects_43_of_clock_reconstructible _ (neg_neg _).symm
    (unique_of_chart_recovery hex read (fun _ _ _ _ _ _ => Subsingleton.elim _ _) recover) h

/-- PM-1 Relational Time forbids counting repeated inert intervals.
Its gap bit still distinguishes schedules. One pattern has eleven
consecutive gap-bearing active positions. The other splits those into
ten and one, so even cyclic rephasing cannot account for the extra run.
This supplies an observable distinction, not a writable chart register.

The pattern is the history being reconstructed, so its freedom is expected
(`gap_patterns_freedom`), and `unique_of_free_history` shows it cannot
carry the chart. -/
theorem gap_bit_available :
    ∃ g h : Fin 32 → ℕ, (∀ i, g i ≤ 1) ∧ (∀ i, h i ≤ 1) ∧
      Sectors.period g = 43 ∧ Sectors.period h = 43 ∧
      Sectors.obs g 10 ≠ Sectors.obs h 10 := by
  refine ⟨fun i => if i.val < 11 then 1 else 0,
    fun i => if i.val < 10 ∨ i.val = 11 then 1 else 0, ?_⟩
  decide +kernel

/-- A concrete admissible 32-active-slot pattern: idle slots `1,3,...,21`. -/
def gapPatternA : Finset (Fin 43) :=
  Finset.univ.filter fun t => t.val % 2 = 0 ∨ 22 ≤ t.val

/-- An inequivalent admissible pattern: idle slots `1,3,...,19,22`. -/
def gapPatternB : Finset (Fin 43) :=
  Finset.univ \ Finset.univ.filter fun t : Fin 43 =>
    (t.val % 2 = 1 ∧ t.val ≤ 19) ∨ t.val = 22

theorem gapPatternA_card : gapPatternA.card = 32 := by decide +kernel
theorem gapPatternB_card : gapPatternB.card = 32 := by decide +kernel
theorem gapPatternA_noAdjacentIdle : NoAdjacentIdle (finRotate 43) gapPatternA := by
  unfold NoAdjacentIdle; decide +kernel
theorem gapPatternB_noAdjacentIdle : NoAdjacentIdle (finRotate 43) gapPatternB := by
  unfold NoAdjacentIdle; decide +kernel

/-- **Different histories fit the same clock.**
Two admissible 32-of-43 no-adjacent-idle patterns are not related by any
rotation `x ↦ k + x` or reflection `x ↦ k - x` of the 43-cycle. -/
theorem gap_patterns_freedom :
    gapPatternA.card = 32 ∧ gapPatternB.card = 32 ∧
      NoAdjacentIdle (finRotate 43) gapPatternA ∧
      NoAdjacentIdle (finRotate 43) gapPatternB ∧
      (∀ k : Fin 43, gapPatternB ≠ gapPatternA.image (fun x => k + x)) ∧
      (∀ k : Fin 43, gapPatternB ≠ gapPatternA.image (fun x => k - x)) := by
  refine ⟨gapPatternA_card, gapPatternB_card, gapPatternA_noAdjacentIdle,
    gapPatternB_noAdjacentIdle, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- **The gap pattern cannot carry the chart.** The gap pattern is the history that Relational Time
asks the substrate to recover (`ScheduleReconstruction.Reconstructible` ranges over all patterns), so
it varies freely on any fixed chart. A local signature then reads the order `D` and the history. Two
charts of the same order can run the same history, their signatures agree, and recovery makes the
charts equivalent. A chart could hide in the pattern only if some patterns were barred on some charts.
This answers `gap_bit_available`: the pattern holds information, but about the history. -/
theorem unique_of_free_history {D : ℤ} {History Signature : Type*}
    (hex : ∃ f : Form, f.PosDef ∧ f.disc = D) (someHistory : History)
    (read : ℤ → History → Signature)
    (recover : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = D → g.disc = D →
      ∀ h k : History, read f.disc h = read g.disc k → Equiv f g) : UniqueClock D :=
  unique_of_chart_recovery hex (fun f => read f.disc someHistory)
    (fun _ _ _ _ df dg => by simp only [df, dg])
    (fun f g hf hg df dg => recover f g hf hg df dg someHistory someHistory)

/-- The observed discriminant alone merges every chart. If each
inequivalent pair must remain recoverable, two levels cost strictly
more than one. Selection excludes that pair only if the incremental
cost also exceeds the saving on the rest of the cycle. -/
theorem unique_of_chart_budget {D : ℤ} {M : Type*} [Fintype M]
    (hex : ∃ f : Form, f.PosDef ∧ f.disc = D)
    (read : Form → M)
    (recover : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = D → g.disc = D →
      read f = read g → Equiv f g)
    (p : ℕ → ℝ) (hp : StrictMono p) (work alt : ℝ)
    (saving : alt - work < p 2 - p 1)
    (chosen : work + p (Fintype.card M) ≤ alt + p 1) : UniqueClock D := by
  refine unique_of_chart_recovery hex read ?_ recover
  intro f g hf hg df dg
  by_contra h
  have hi : Function.Injective (encode (fun _ : Bool => D) (fun i => if i then read f else read g)) := by
    intro i j he
    have e := congrArg Prod.snd he
    cases i <;> cases j <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
  have hk := retained_pair_cost _ _ rfl hi p hp
  linarith [hp.monotone hk.1]

/-- The short-period competitor at the level of forms. A unit
surcharge per extra label still beats 43 at a 32-slot base. This
does not assert an embedded plane or a common survival exposure. -/
theorem positive_price_insufficient :
    (∃ f : Form, f.PosDef ∧ f.disc = -32) ∧ ¬ UniqueClock (-32) ∧
    (32:ℝ) + 2 < 43 + 1 := by
  exact ⟨⟨⟨1,0,8⟩,by decide⟩, by rw [clock_unique_iff _ (by decide) (by decide)]; decide,
    by norm_num⟩

end Clock
/-- Maximin on the joint sample suffices for the boundary charge.
No independence of five separately prepared marginals is assumed. -/
theorem toll_of_joint_maximin (p : TollSampleSpace → ℝ)
    (h : PersistenceMaximin.Maximin p) :
    (∑ x ∈ tollBoundaryEvent, p x) = tollTerm baseline :=
  (PersistenceMaximin.maximin_event h tollBoundaryEvent).trans uniform_toll

end E8Substrate
