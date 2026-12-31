import E8Transitions.FieldOfOne
import HadronAction.ElectricSplit
import HadronAction.HeldNucleon
import HadronAction.PairExchange

/-!
# One total for the proton and the neutron

The two nucleons have the same terms and the same strengths. What is different is what is in them: uud and udd. So which terms can tell them apart?

| Term | Does it tell them apart? | Theorem |
| --- | --- | --- |
| Hops of the quarks | **No.** Turn the axis of time and go back: each hop of u is one of d, with the same ticks. So the hops there and back are the same matrix | `same_hops`, `hops_alike` |
| Exchange of colours and of spins | No. The two states are mirror images, and each place of the odd quark has one third of the weight | `slices` |
| Walls | Yes, by the rate of d less the rate of u, and by nothing else | `wall_gap` |
| Electric field | Yes. **The proton pays more**, by one third of the field at a charge and two thirds of the field between the two like quarks. The pairs of unlike quarks drop out | `contrast`, `like_pair`, `uniform` |

**So the neutron costs more only by d less u, and electricity takes some of it back** (`relaxed_bound`). The two may have different orbits.

`scalar_iff`: if the three quarks are not at equal distances, the electric rate depends on which one is the odd one. Then the place and the kind of a quark are not independent, and the state of spin and kind of `AxialCount` alone is no state of one rate.

**Premises.** The electric field is that of charges at rest (`E8Transitions.FieldOfOne`). The terms that are not electric do not tell the two apart but by a constant `u`.
-/

noncomputable section
namespace HadronAction.ProtonNeutron
open ElectricSplit HadronSubstrate AxialCount SpinFlavor BaryonTick JointRoutine

/-! ## The hops -/

/-- The hop back, with the axis of time turned. -/
def back (m : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × ℕ) : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × ℕ := ((-m.2.1.1, m.2.1.2), (-m.1.1, m.1.2), m.2.2)

/-- **The hops of d are the hops of u back**, each as often. -/
theorem same_hops : ∀ c : Fin 3, (moves 1 (downL c) (downR c)).Perm ((moves 1 (upL c) (upR c)).map back) := by
  have h : ∀ c : Fin 3, (moves 1 (downL c) (downR c)).isPerm ((moves 1 (upL c) (upR c)).map back) = true := by decide +kernel
  exact fun c => List.isPerm_iff.1 (h c)

/-- The matrix of a list of hops, with a price `g` for each number of ticks. -/
def hops (g : ℕ → ℂ) (l : List ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × ℕ)) (x y : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (l.map fun m => if m.1 = x ∧ m.2.1 = y then g m.2.2 else 0).sum

/-- **There and back the hops of u and of d are one matrix**, for each price of the ticks. The rows are named with the axis of time turned. -/
theorem hops_alike (g : ℕ → ℂ) (c : Fin 3) (x y : ℤ × ℤ × ℤ × ℤ) :
    let u := hops g (moves 1 (upL c) (upR c)); let d := hops g (moves 1 (downL c) (downR c))
    let f := fun z : ℤ × ℤ × ℤ × ℤ => (-z.1, z.2)
    d (f x) (f y) + d (f y) (f x) = u x y + u y x := by
  intro u d f
  have one (x y : ℤ × ℤ × ℤ × ℤ) : d (f x) (f y) = u y x := by
    simp only [d, u, hops]
    rw [((same_hops c).map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    simp only [Function.comp, back, f, Prod.ext_iff, neg_inj]
    refine if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl
  rw [one, one, add_comm]

/-! ## The walls -/

/-- At equal colour strength the fixed-slot wall gap is just d minus u. -/
theorem wall_gap (q : Quark → E8Action.Execution.MovingRecord.LightParams) (c : ℝ) :
    HeldNucleon.rate .neutron q c - HeldNucleon.rate .proton q c =
      ((E8Action.Execution.MovingRecord.lightEnergy (q .down).ε (q .down).m - E8Action.Execution.MovingRecord.lightEnergy (q .up).ε (q .up).m : ℝ) : ℂ) := by
  simp [HeldNucleon.rate, HeldNucleon.energy, Nucleon.content]

/-! ## The states and the electric field -/

/-- At fixed positions, the off-diagonal entry x i joins the two
quarks other than i. Equal self entries d are supplied. -/
def kernel (d : ℚ) (x : Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![d,x 2,x 1],![x 2,d,x 0],![x 1,x 0,d]]

/-- Pointwise electric bill of the actual flavour labels. -/
def bill (d : ℚ) (x : Fin 3 → ℚ) (n : Bool) (k : Fin 3) :=
  cost (kernel d x) (fun i => (parts n k i).charge)

/-- All three placements occur with equal squared weight in each
spin-flavour vector. Flipping the labels relates the two up to sign. -/
theorem slices :
    ∀ k : Fin 3,
      let f := fun a b c => component proton (decide (k = 0)) (decide (k = 1)) (decide (k = 2)) a b c
      let g := fun a b c => component neutron (decide (k ≠ 0)) (decide (k ≠ 1)) (decide (k ≠ 2)) a b c
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (f a b c)^2) = 24 ∧
      ∀ a b c, g a b c = -f a b c := by
  unfold neutron
  rw [← protonLit_eq]
  decide +kernel

/-- Only the like-flavour pair survives the subtraction. -/
theorem contrast (d : ℚ) (x : Fin 3 → ℚ) (k : Fin 3) :
    bill d x false k - bill d x true k = (d + 2*x k)/3 := by
  fin_cases k <;> norm_num [bill,cost,kernel,parts,Fin.sum_univ_three,
    Quark.charge_up,Quark.charge_down] <;> ring

/-- A fixed geometry gives a scalar electric rate on all occupied
flavour placements exactly when all three pair entries coincide. -/
theorem scalar_iff (d : ℚ) (x : Fin 3 → ℚ) (n : Bool) :
    (∀ i j, bill d x n i = bill d x n j) ↔ ∀ i j, x i = x j := by
  have diff (i j : Fin 3) :
      bill d x n i - bill d x n j = (if n then 2/3 else 4/3) * (x i - x j) := by
    cases n <;> fin_cases i <;> fin_cases j <;>
      norm_num [bill,cost,kernel,parts,Fin.sum_univ_three,Quark.charge_up,Quark.charge_down] <;> ring
  constructor
  · intro h i j
    have e := diff i j
    rw [h i j] at e
    split_ifs at e <;> linarith
  · intro h i j
    have e := diff i j
    rw [h i j] at e
    linarith

section field
open E8Transitions.WidePair E8Transitions.FieldOfOne Filter Topology

/-- Real link field evaluated on the three charges, with a common
self term. Slot 2 carries the odd flavour. The three entries of x
are displacements opposite slots 0, 1 and 2. -/
def electric (G : Place → ℝ) (x : Fin 3 → Place) (n : Bool) : ℝ :=
  let q := fun i => ((parts n 2 i).charge : ℝ)
  G 0 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) +
    2 * (G (x 0) * q 1 * q 2 + G (x 1) * q 0 * q 2 + G (x 2) * q 0 * q 1)

theorem like_pair (G : Place → ℝ) (x : Fin 3 → Place) :
    electric G x false - electric G x true = (G 0 + 2*G (x 2))/3 := by
  norm_num [electric,parts,Quark.charge_up,Quark.charge_down]
  ring

theorem origin {G : Place → ℝ} (law : Field 1 G) (pos : ∀ p, 0 ≤ G p) :
    1/12 ≤ G 0 := by
  have h : out G 0 ≤ ∑ _ : Fin 6, 2*G 0 := by
    apply Finset.sum_le_sum
    intro a _
    linarith [pos (0 + hop a), pos (0 - hop a)]
  rw [law 0] at h
  norm_num at h
  linarith

/-- On the infinite lattice the electric contrast has a uniform
lower bound, even before averaging over any orbit. -/
theorem uniform {G : Place → ℝ} (law : Field 1 G) (fades : Tendsto G cofinite (𝓝 0))
    (x : Fin 3 → Place) : 1/36 ≤ electric G x false - electric G x true := by
  have pos := not_below fades (fun p => by rw [law]; split <;> norm_num)
  rw [like_pair]
  linarith [origin law pos, pos (x 2)]

theorem field_example : ∃ G, Field 1 G ∧ Tendsto G cofinite (𝓝 0) ∧
    ∀ x, 1/36 ≤ electric G x false - electric G x true := by
  obtain ⟨G,h,_,f⟩ := there (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨G,h,f,uniform h f⟩

/-- A supplied common variational action. A v is the mirror-even
part, u the constant d minus u contribution and a the multiplier
of the full electric quadratic form. -/
def action {X Y : Type} [Fintype Y] (A : X → ℝ) (u a : ℝ)
    (G : Place → ℝ) (x : Y → Fin 3 → Place) (w : X → Y → ℝ) (n : Bool) (v : X) :=
  A v + (if n then u else 0) + a * ∑ y, w v y * electric G (x y) n

/-- The neutron can relax independently. Testing just the mirror
of the proton state already gives the bound. -/
theorem relaxed_bound {X Y : Type} [Fintype Y] (A : X → ℝ) (u a : ℝ) (ha : 0 ≤ a)
    {G : Place → ℝ} (law : Field 1 G) (fades : Tendsto G cofinite (𝓝 0))
    (x : Y → Fin 3 → Place) (w : X → Y → ℝ) (p n : X)
    (pos : ∀ y, 0 ≤ w p y) (unit : ∑ y, w p y = 1)
    (best : ∀ v, action A u a G x w true n ≤ action A u a G x w true v) :
    action A u a G x w true n - action A u a G x w false p ≤ u - a/36 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (uniform law fades (x y)) (pos y))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, unit] at h
  have step := best p
  simp only [action, Bool.false_eq_true, ite_false, ite_true] at step ⊢
  linarith [mul_le_mul_of_nonneg_left h ha]

/-- Moving the self bill into one-body rates removes the uniform
origin contribution. The like-pair part has no positive floor. -/
theorem no_pair_floor {G : Place → ℝ} (fades : Tendsto G cofinite (𝓝 0))
    (b : ℝ) (hb : 0 < b) :
    ∃ x, electric G x false - electric G x true - G 0 / 3 < b := by
  have t := fades.eventually (gt_mem_nhds (show (0 : ℝ) < 3*b/2 by linarith))
  obtain ⟨p,hp⟩ := t.exists
  refine ⟨fun _ => p, ?_⟩
  rw [like_pair]
  change G p < 3*b/2 at hp
  linarith

end field

end HadronAction.ProtonNeutron
