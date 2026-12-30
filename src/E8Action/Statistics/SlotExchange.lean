import E8Action.CarrierStatistics
import E8Action.Machine.CarrierRootGate
import E8Action.Machine.RegisterHamiltonian
import E8Action.Machine.SiteSeparation
import Mathlib.Tactic

/-!
# Two carriers on the slots that are there

* `independent`, `words`, `symmetric_tick`: the tick and the root words move the contents of slots. Then two carriers do move each as if alone, but no two slots are ever brought together. A state that is the same after the exchange goes on for ever, so **relabelings alone do not settle the sign**.
* `cross_bank`: two carriers in banks that never mix do not test the sign either.
* `triangle`, `root_triangle`: the supplied rule for more than one carrier (`RegisterHamiltonian.hop`) only blocks a full slot. Two carriers that change places through an empty slot then get the factor `+1`. `sign_obstruction`: no choice of phases for the states repairs this. **So that rule is not free motion of carriers with the minus sign.** The product is of table entries and is no program that has been admitted.

What decides between the rules is in `SameOperation`.
-/
noncomputable section
namespace E8Action.SlotExchange
open Matrix CarrierStatistics CarrierEvents CarrierWeyl CarrierParity CoherentPreparation
open IndependentRegisters RegisterHamiltonian

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- A cell lookup cannot give a two-input row, even after composition. -/
theorem no_meet (f : X → X) (p a b : X) (ab : a ≠ b)
    (U : Matrix X X ℂ) (one : ∀ j, j ≠ f p → U p j = 0) :
    U p a = 0 ∨ U p b = 0 := by
  by_cases h : a = f p
  · exact Or.inr (one b (by rw [← h]; exact ab.symm))
  exact Or.inl (one a h)

/-- On any cell permutation the independent action is exact reindexing. -/
theorem independent (f : Equiv.Perm X) (Ψ : X → X → ℂ) (a b : X) :
    together (f.permMatrix ℂ) Ψ a b = Ψ (f a) (f b) := by
  simp [together, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- The actual reference walk permits a symmetric excluded state at all ticks. -/
theorem symmetric_tick (o : X) (e : Equiv.Perm X) :
    let Ψ : X × NativeCarrierState.C → X × NativeCarrierState.C → ℂ :=
      fun a b => if a = b then 0 else 1
    swap Ψ = Ψ ∧ (∀ a, Ψ a a = 0) ∧ together (RootCarrierWalk.update o e) Ψ = Ψ ∧
    Ψ (o, SiteSeparation.axisLabel 0) (o, SiteSeparation.axisLabel 1) = 1 := by
  intro Ψ
  have h : SiteSeparation.axisLabel 0 ≠ SiteSeparation.axisLabel 1 := by decide +kernel
  refine ⟨?_, by simp [Ψ], ?_, by simp [Ψ,h]⟩
  · funext i j; simp [swap, Ψ, eq_comm]
  · rw [NativeCarrierProtocol.matrix_eq]
    funext i j
    rw [independent]
    simp [Ψ]

/-- The two banks distinguish two occupied slots even with the same label. -/
theorem same_name (a : X) : occupied (encode (a,a)) = 2 :=
  occupied_encode _

/-- A full destination blocks the existing higher-occupation hop. -/
theorem blocked {i j : X} (ne : i ≠ j) (q r : Configuration X Unit)
    (full : q (.inl j) = true) : hop i j q r = 0 := by
  simp [hop, ne, number, mul_sub, diagonal_mul_diagonal, diagonal_mul, full]

/-- Two occupied first-bank slots. Their order carries no tag. -/
def both {b : Type} (x y : X) : Configuration X b
  | .inl i => decide (i = x ∨ i = y)
  | .inr _ => false

omit [Fintype X] in
theorem unordered {b : Type} (x y : X) : both (b := b) x y = both y x := by
  funext s; cases s <;> simp [both, or_comm]

theorem through_empty {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    hop (b := Unit) z x (both z y) (both x y) = 1 := by
  have move : update (Equiv.swap z x) (Equiv.refl Unit) (both z y) = both x y := by
    funext s
    cases s with
    | inr => rfl
    | inl i =>
      by_cases h : i = z
      · subst i; simp [update, both, xz, xy, xz.symm, yz.symm]
      by_cases t : i = x
      · subst i; simp [update, both]
      simp [update, both, Equiv.swap_apply_def, h, t]
  simp [hop, xz.symm, number, mul_sub, diagonal_mul_diagonal, diagonal_mul,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, move, both, xy, xz]

/-- Product of the bare register entries, with all three one-body weights
factored out. This tests the exchange sign, not a pulse probability. -/
theorem triangle {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    hop (b := Unit) z x (both z y) (both x y) * hop (b := Unit) x y (both x z) (both z y) *
      hop (b := Unit) y z (both x y) (both x z) = 1 := by
  have a := through_empty xy xz yz
  have b := through_empty yz xy.symm xz.symm
  have c := through_empty xz.symm yz.symm xy
  rw [unordered y z] at b
  rw [unordered y x, unordered z x] at c
  rw [a,b,c]; norm_num

/-- The three edges are carrier moves of actual simple-root words. -/
theorem root_triangle :
    let x := SiteSeparation.axisLabel 0
    let y := SiteSeparation.axisLabel 1
    let z := SiteSeparation.axisLabel 2
    simple 0 0 x = y ∧ simple 0 1 y = z ∧ simple 0 0 (simple 0 1 (simple 0 0 x)) = z ∧
    hop (b := Unit) z x (both z y) (both x y) * hop (b := Unit) x y (both x z) (both z y) *
      hop (b := Unit) y z (both x y) (both x z) = 1 := by
  refine ⟨?_,?_,?_,triangle ?_ ?_ ?_⟩ <;> decide +kernel

/-- No choice of phases for the two-full configurations makes all three
bare hop ratios into independent transport of an alternating amplitude.
The relative weight at each edge is taken after dividing by the one-body entry. -/
theorem sign_obstruction {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (tag : X → X → ℂ) (live : tag x y ≠ 0)
    (a : tag z y = hop (b := Unit) z x (both z y) (both x y) * tag x y)
    (b : tag z x = hop (b := Unit) x y (both x z) (both z y) * tag z y)
    (c : tag y x = hop (b := Unit) y z (both x y) (both x z) * tag z x) :
    tag y x ≠ -tag x y := by
  have h : tag y x = tag x y := by
    rw [c,b,a]
    calc
      _ = (hop (b := Unit) z x (both z y) (both x y) * hop (b := Unit) x y (both x z) (both z y) *
        hop (b := Unit) y z (both x y) (both x z)) * tag x y := by ring
      _ = _ := by rw [triangle xy xz yz, one_mul]
  intro t
  apply live
  linear_combination (t - h) / 2

open SiteSeparation

/-- A two-slot amplitude supported across distinct invariant banks can
never be tested by a same-slot collision, for either exchange sign. -/
theorem cross_bank {X B : Type} [Fintype X] (bank : X → B)
    (V : Matrix X X ℂ) (separate : ∀ p i j, V p i ≠ 0 → V p j ≠ 0 → bank i = bank j)
    (Ψ : X → X → ℂ) (cross : ∀ i j, bank i = bank j → Ψ i j = 0) (p : X) :
    together V Ψ p p = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases a : V p i = 0
  · simp [a]
  by_cases b : V p j = 0
  · simp [b]
  rw [cross i j (separate p i j a b),mul_zero]

/-- Every word in the native tick/root instruction set keeps the same
symmetric, diagonal-free two-slot table by independent reindexing. -/
theorem words {X : Type} [DecidableEq X] (w : List (Step X)) (a b : X × NativeCarrierState.C) :
    (if play w a = play w b then (0:ℂ) else 1) = if a = b then 0 else 1 := by
  simp only [(play_injective w).eq_iff]
end E8Action.SlotExchange
