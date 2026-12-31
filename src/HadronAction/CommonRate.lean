import HadronAction.HeldNucleon

/-!
# What the total of a nucleon can say, and what it can not

**1. Its zero says nothing** (`any_rate`, `gap_stays`). Add one rate to all states of the same quarks. Each held record stays held, and each difference of two rates stays. So a held nucleon can have any rate, for each strength of its terms (`closes`). **That its total is the cone of `1849` units is then no condition on a term or on a strength.** The cone is an account of the room that a nucleon holds (`HadronAction.NucleonGross`), and the total has the differences: from the nucleon to the Δ, and from two nucleons apart to two at one place. In both the quarks are the same, and the common rate drops out.

**2. At one place the strength of the colour exchange says nothing** (`only_singlet`, `colour_is_common`). Let three quarks be at one place, and let no colour go out by a link. Then each colour step on the whole gives nothing. **The one state that is left is the singlet**, so the colour exchange has the same rate `−3c` in all states that are there. It is a part of the common rate. So `c` is no number that has to be found.

What then holds the three together? A quark that goes away takes its colour along and writes on the links (`E8Action.LinkWorld.must_write`), and each link that has colour costs something at each refresh (`HadronAction.Orbit.separated`). Two strengths are left: the hop, and the price of a link.

**Limits.** The common rate is one number for each set of quarks. It is not free between sets that turn into each other, such as a pair that ends as light.
-/

noncomputable section
namespace HadronAction.CommonRate
open Matrix PersistenceMechanics.HeldRecord HeldNucleon HadronSubstrate NucleonInterface E8Action.ColourSinglet

section zero
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shift (M : Matrix ι ι ℂ) (u : ℂ) (φ : ι → ℂ) : (M + u • 1) *ᵥ φ = M *ᵥ φ + u • φ := by
  rw [add_mulVec, smul_mulVec, one_mulVec]

/-- **A held record can have any rate**, by one rate for all states. -/
theorem any_rate {M : Matrix ι ι ℂ} {z : ℂ} {ψ : ι → ℂ} {s : ι → Bool} (h : Held M z ψ s) (R : ℂ) : Held (M + (R - z) • 1) R ψ s where
  there := h.there
  turns := by rw [shift, h.turns, ← add_smul]; congr 1; ring
  joined := fun e => h.joined (by
    rw [shift] at e
    rw [eq_sub_of_add_eq e, ← sub_smul]; congr 1; ring)

/-- **The differences stay.** -/
theorem gap_stays (M : Matrix ι ι ℂ) (u : ℂ) {y z : ℂ} {φ ψ : ι → ℂ} (a : M *ᵥ φ = y • φ) (b : M *ᵥ ψ = z • ψ) :
    (M + u • 1) *ᵥ φ = (y + u) • φ ∧ (M + u • 1) *ᵥ ψ = (z + u) • ψ ∧ (y + u) - (z + u) = y - z := by
  refine ⟨?_, ?_, by ring⟩
  · rw [shift, a, add_smul]
  · rw [shift, b, add_smul]
end zero

/-- **The cone selects no strength**: for each `c` that is not zero there is a total with the same differences that holds the nucleon at `1849`. -/
theorem closes (n : Nucleon) (q : Quark → E8Action.Execution.MovingRecord.LightParams) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : ℂ, Held (HeldNucleon.total n q c + u • 1) 1849 (state n q) (fun x => decide (x.2.2.2.1 = 0)) :=
  ⟨_, any_rate (nucleon_held n q c hc HeldNucleon.split.1 HeldNucleon.split.2) 1849⟩

/-! ## Three colours at one place -/

/-- The colour `b` turns to `a` in one of the three quarks, summed over the three. -/
def step (a b : Fin 3) (ψ : Colours → ℂ) : Colours → ℂ := fun x =>
  (if x.1 = a then ψ (b, x.2.1, x.2.2) else 0) + (if x.2.1 = a then ψ (x.1, b, x.2.2) else 0) + (if x.2.2 = a then ψ (x.1, x.2.1, b) else 0)

/-- **If no colour goes out, only the singlet is left.** -/
theorem only_singlet (ψ : Colours → ℂ) (closed : ∀ a b, a ≠ b → step a b ψ = 0) : ψ = ψ (0, 1, 2) • singlet := by
  have h (a b : Fin 3) (n : a ≠ b) (x : Colours) := congrFun (closed a b n) x
  have p1 := h 0 1 (by decide) (0, 0, 2)
  have p2 := h 1 2 (by decide) (0, 1, 1)
  have p3 := h 0 1 (by decide) (2, 0, 0)
  have p4 := h 1 2 (by decide) (1, 1, 0)
  have p5 := h 0 2 (by decide) (0, 1, 0)
  simp [step] at p1 p2 p3 p4 p5
  funext ⟨a, b, c⟩
  have same (a b c d : Fin 3) (hc : d ≠ c) (ha : a ≠ d) (hb : b ≠ d) : ψ (a, b, c) = 0 ∧ ψ (a, c, b) = 0 ∧ ψ (c, a, b) = 0 := by
    have u := h d c hc (a, b, d)
    have v := h d c hc (a, d, b)
    have w := h d c hc (d, a, b)
    simp [step, ha, hb] at u v w
    exact ⟨u, v, w⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [singlet, eps3] <;>
    first
    | exact (same _ _ _ 0 (by decide) (by decide) (by decide)).1
    | exact (same _ _ _ 1 (by decide) (by decide) (by decide)).1
    | exact (same _ _ _ 2 (by decide) (by decide) (by decide)).1
    | linear_combination p1
    | linear_combination p2
    | linear_combination p3
    | linear_combination p4
    | linear_combination p5
    | linear_combination p1 - p5
    | linear_combination p2 - p5
    | linear_combination p5 - p1
    | linear_combination p5 - p2
    | linear_combination p4 - p5
    | linear_combination p3 - p5

/-- The singlet is such a state. -/
theorem singlet_closed (a b : Fin 3) (ne : a ≠ b) : step a b singlet = 0 := by
  funext ⟨x, y, z⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl ne | (fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [step, singlet, eps3])

/-- **So the colour exchange has one rate for all that is there.** -/
theorem colour_is_common (c : ℝ) (ψ : Colours → ℂ) (closed : ∀ a b, a ≠ b → step a b ψ = 0) :
    ((c : ℂ) • exchange) *ᵥ ψ = (c * -3 : ℂ) • ψ := by
  rw [only_singlet ψ closed, mulVec_smul, smul_mulVec, singlet_turns, smul_smul, smul_smul, smul_smul]
  congr 1; ring

end HadronAction.CommonRate
