import HadronAction.HeldNucleon
import HadronAction.TotalPillars

/-!
# A quark and an antiquark: the six pillars of a pair

The parts are of any kind, so this is for pions, kaons and all pairs above them.

| Pillar | For a pair | Where |
| --- | --- | --- |
| Protocol | The two are one record by their colours, for any two parts with a hold (`held`), against each split | here |
| Map, Toll | A part that leaves writes on the links between the two, and to leave costs a link at least | `TotalPillars.read` |
| Margin, Governor | The mean number of links has a bound at all times, and far is rare. The start is smaller than for three (`start_small`) | `TotalPillars.few_links`, `far_is_rare` |
| Capacity | The room is finite by the same bound. The zero of the total is free (`HadronAction.CommonRate.any_rate`). A pair holds no cone, for it is open (`HadronAction.ClosedHold`), so its zero is not fixed as for a nucleon | the zero is a premise of the rows |

**Its field** (`bill_is`): `(S − K)/2` times the squares and `K/2` times the square of the whole charge, as for three. A neutral pair at one place pays nothing (`neutral`), and a charged one half of a unit (`charged`).

**By hand.** With `S = σ` a charged pion would be `1.3` MeV dearer than the neutral one, and `4.6` is measured. The row has nine returns of a charge there (HadronConstants `CompositeTemplate`), and this fits. So the unit charge of a pair costs more than that of a nucleon, or the nine returns are another act. The two do not go together yet.
-/

noncomputable section
namespace HadronAction.PairPillars
open Matrix Finset PersistenceMechanics.HeldRecord E8Action.Execution.MovingRecord HeldNucleon

/-! ## Protocol -/

/-- The colour of the quark and that of the antiquark. -/
abbrev Two := Fin 3 × Fin 3

/-- The two trade a colour: each pair that matches goes over to each other one. -/
def trade : Matrix Two Two ℂ := of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0

/-- The pair with no colour. -/
def match2 : Two → ℂ := fun x => if x.1 = x.2 then 1 else 0

theorem trade_apply (φ : Two → ℂ) (a b : Fin 3) : (trade *ᵥ φ) (a, b) = if a = b then φ (0, 0) + φ (1, 1) + φ (2, 2) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [trade, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]

theorem match_turns : trade *ᵥ match2 = (3 : ℂ) • match2 := by
  funext ⟨a, b⟩
  rw [trade_apply]
  simp only [match2, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- **Held against each split of the colours.** -/
theorem match_held {s : Two → Bool} (some_in : cut s match2 ≠ 0) (some_out : cut s match2 ≠ match2) : Held trade 3 match2 s where
  there := fun h => some_in (by rw [h]; funext i; simp [cut])
  turns := match_turns
  joined := fun h => by
    have e (a : Fin 3) := congrFun h (a, a)
    have b (x : Two) : cut s match2 x = if s x then match2 x else 0 := rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp only [trade_apply, Pi.smul_apply, smul_eq_mul, b, match2, ite_true] at e0 e1 e2
    have all : s (1, 1) = s (0, 0) ∧ s (2, 2) = s (0, 0) := by
      cases h0 : s (0, 0) <;> cases h1 : s (1, 1) <;> cases h2 : s (2, 2) <;> simp [h0, h1, h2] at e0 e1 e2 ⊢
    cases h0 : s (0, 0)
    · refine some_in (funext fun x => ?_)
      obtain ⟨a, c⟩ := x
      fin_cases a <;> fin_cases c <;> simp [cut, match2, all, h0]
    · refine some_out (funext fun x => ?_)
      obtain ⟨a, c⟩ := x
      fin_cases a <;> fin_cases c <;> simp [cut, match2, all, h0]

theorem split : cut (fun x : Two => decide (x.1 = 0)) match2 ≠ 0 ∧ cut (fun x : Two => decide (x.1 = 0)) match2 ≠ match2 :=
  ⟨fun h => by have := congrFun h (0, 0); simp [cut, match2] at this, fun h => by have := congrFun h (1, 1); simp [cut, match2] at this⟩

section whole
variable (q a : LightParams) (c : ℝ)

abbrev Whole := Fin 2 × Fin 2 × Two

def total : Matrix Whole Whole ℂ := both (recordGenerator q.ε q.m) (both (recordGenerator a.ε a.m) ((c : ℂ) • trade))
def state : Whole → ℂ := pair (lightMode q.ε q.m) (pair (lightMode a.ε a.m) match2)
def rate : ℂ := lightEnergy q.ε q.m + (lightEnergy a.ε a.m + c * 3)

/-- **A quark and an antiquark of any kinds are one held record.** -/
theorem held {c : ℝ} (hc : c ≠ 0) {s : Two → Bool} (some_in : cut s match2 ≠ 0) (some_out : cut s match2 ≠ match2) : Held (total q a c) (rate q a c) (state q a) fun x => s x.2.2 := by
  have h : Held ((c : ℂ) • trade) (c * 3) match2 s :=
    { there := (match_held some_in some_out).there
      turns := by rw [smul_mulVec, match_turns, smul_smul]
      joined := fun h => (match_held some_in some_out).joined (by
        rw [smul_mulVec, ← smul_smul] at h
        exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hc) h) }
  exact (h.right (part_held a).there (part_held a).turns).right (part_held q).there (part_held q).turns

end whole

/-! ## Margin -/

/-- **The start**: two parts at one place have the bill `4.59` at most, so with `4.7` for a link less than one link in the mean. -/
theorem start_small : 2 * (√168 * (1 / (4 * √2))) < 4.59 ∧ (4.59 : ℝ) / 4.7 < 1 := by
  have h := TotalPillars.start_small.1
  constructor <;> linarith

/-! ## The field -/

/-- The bill of the field of two charges. -/
def bill (S K q a : ℚ) : ℚ := S / 2 * (q ^ 2 + a ^ 2) + K * (q * a)

theorem bill_is (S K q a : ℚ) : bill S K q a = (S - K) / 2 * (q ^ 2 + a ^ 2) + K / 2 * (q + a) ^ 2 := by unfold bill; ring

/-- **A neutral pair**: it pays only for being apart. -/
theorem neutral (S K q : ℚ) : bill S K q (-q) = (S - K) * q ^ 2 := by unfold bill; ring

/-- **A pair with one unit at one place.** -/
theorem charged {S q a : ℚ} (one : q + a = 1) : bill S S q a = S / 2 := by rw [bill_is, one]; ring

end HadronAction.PairPillars
