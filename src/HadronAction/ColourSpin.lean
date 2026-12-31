import HadronAction.HeldNucleon
import HadronAction.PairExchange
import E8Action.ClockAlignment

/-!
# Does one operation hold the nucleon and give its spin gap?

A nucleon is held as a whole by an exchange of colours (`HeldNucleon`). Its three quarks also have a price for spins alike. Two totals do both, and they differ in what one exchange does.

| Rule | Colours change, spins stay | Colours and spins change | Nucleon | Δ |
| --- | --- | --- | --- | --- |
| Two terms (`separate`): colours with the strength `c`, spins with the price `k` | `c` | `0` | `−3c + 3k/2` | `−3c + 3k` |
| One term (`mixed`, `with_walls`): colour and spin of a pair go together | `0` | `−k/2` | `3k/2` | `3k` |

The columns two and three are `distinguish`. If u and d go along as well, there is no gap (`full_swap`).

**One root of E8 can not change colour and spin.** To change the colour `b` to `a` is the step `e_a − e_b` in the internal space. It has the whole length of a root. **So nothing is left for a step in spacetime** (`no_joint_root`), and the spin is in the spacetime part (`ParticleAction.WalkSpinTransport.internal_clifford`). The entry with both changes is then zero, and this leaves the one term no strength at all (`one_term_is_none`). The two simple roots that exchange colours are in `HadronSubstrate.ColourNames.colour_moves`. **So with one root for each quark in an exchange, colour and spin are two terms, and `k` does not give `c`.**

**A quark can not change its colour alone and keep the clock** (`only_in_pairs`). Each internal root moves the clock. A pair with opposite roots does not. So the exchange is the least change of colour that the clock does not see.

**Premises.** Each quark of an exchange takes one root. A term made of two roots for each quark is not shut out by this. The strengths `c` and `k` are put in. At one place `c` is a part of the common rate (`HadronAction.CommonRate.colour_is_common`).
-/

noncomputable section
namespace HadronAction.ColourSpin
open Matrix HeldNucleon BaryonTick PairExchange PersistenceMechanics.HeldRecord
open HadronSubstrate NucleonInterface E8Action.ColourSinglet

abbrev Spins := Bool × Bool × Bool
abbrev X := Colours × Spins

def vec (f : Fibre) : Spins → ℂ := fun (a,b,c) => f a b c

def pull {ι : Type} [DecidableEq ι] (p : ι → ι) : Matrix ι ι ℂ :=
  of fun i j => if j = p i then 1 else 0

theorem pull_at {ι : Type} [DecidableEq ι] [Fintype ι] (p : ι → ι) (v : ι → ℂ) (x : ι) :
    (pull p *ᵥ v) x = v (p x) := by simp [pull, mulVec, dotProduct]

/-- Supplied pair action leaving flavour fixed. The separate colour and spin
generators give another action. Strength k is per aligned pair. -/
def mixed (k : ℝ) : Matrix X X ℂ :=
  ((k : ℂ)/2) • ((3 : ℂ) • (1 : Matrix X X ℂ) -
    pull (fun ((a,b,c),i,j,l) => ((b,a,c),j,i,l)) -
    pull (fun ((a,b,c),i,j,l) => ((a,c,b),i,l,j)) -
    pull (fun ((a,b,c),i,j,l) => ((c,b,a),l,j,i)))

theorem act (k : ℝ) (v : X → ℂ) (a b c : Fin 3) (i j l : Bool) :
    (mixed k *ᵥ v) ((a,b,c),i,j,l) = k / (2 : ℂ) *
    (3*v ((a,b,c),i,j,l) - v ((b,a,c),j,i,l) -
      v ((a,c,b),i,l,j) - v ((c,b,a),l,j,i)) := by
  simp only [mixed, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, pull_at]

theorem on_singlet (k : ℝ) (f : Fibre) :
    mixed k *ᵥ pair singlet (vec f) =
    ((k : ℂ)* (3/2)) • pair singlet (vec (f + sym f)) := by
  funext ⟨⟨a,b,c⟩,i,j,l⟩
  have h : eps3 c b a = -eps3 a b c := by
    rw [(colour_laws b c a).2.1, (colour_laws b a c).2.2, (colour_laws a b c).2.1, neg_neg]
  rw [act]
  simp only [pair, singlet, vec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    (colour_laws a b c).2.1, (colour_laws a b c).2.2, h]
  linear_combination (k : ℂ) * eps3 a b c * generator f i j l

def face (x : X) := decide (x.1.1 = 0)

/-- Outside the cut only the first transposition reaches the retained colours. -/
theorem joined (k : ℝ) (hk : k ≠ 0) (f : Fibre) (hf : vec f ≠ 0)
    (r : ℂ) (ht : mixed k *ᵥ pair singlet (vec f) = r • pair singlet (vec f)) :
    Held (mixed k) r (pair singlet (vec f)) face where
  there := fun h => hf ((pair_zero.mp h).resolve_left
    (fun e => HeldNucleon.split.1 (by rw [e]; funext x; simp [cut])))
  turns := ht
  joined := fun h => hf (by
    funext ⟨i,j,l⟩
    have t := congrFun h ((1,0,2),j,i,l)
    rw [act] at t
    norm_num [face,cut,pair,vec,singlet,eps3,hk] at t ⊢
    exact t)

set_option synthInstance.maxSize 2048 in
theorem with_walls (n : Nucleon) (q : Quark → E8Action.Execution.MovingRecord.LightParams) (k : ℝ) (hk : k ≠ 0)
    (f : Fibre) (hf : vec f ≠ 0) (s : ℂ) (hs : sym f = s • f) :
    Held (both (gen n q 0) (both (gen n q 1) (both (gen n q 2) (mixed k))))
      (energy n q 0 + (energy n q 1 + (energy n q 2 + k * (3/2 : ℂ) * (1+s))))
      (pair (mode n q 0) (pair (mode n q 1) (pair (mode n q 2) (pair singlet (vec f)))))
      (fun x => face x.2.2.2) := by
  have a := one_part n q
  have t := joined k hk f hf (k * (3/2 : ℂ) * (1+s)) (by
    rw [on_singlet, hs]
    funext ⟨x,i,j,l⟩
    simp [pair,vec]; ring)
  exact ((t.right (a 2).there (a 2).turns).right (a 1).there (a 1).turns).right
    (a 0).there (a 0).turns

open HadronSubstrate.AxialCount HadronSubstrate.SpinFlavor

theorem lower (v : Vec) (h : v = proton ∨ v = neutron) (i j l : Bool) :
    let f : Fibre := fun a b c => component v i j l a b c
    sym f = (0 : ℂ) • f := by
  intro f
  have t : spinStep true f = f := nucleon_phase true v h i j l
  rw [zero_smul]
  funext a b c
  have e := congrFun (congrFun (congrFun t a) b) c
  change f a b c - 2 * sym f a b c = f a b c at e
  change sym f a b c = 0
  linear_combination -e / 2

theorem examples :
    (∃ i j l a b c, component proton i j l a b c ≠ 0) ∧
    (∃ i j l a b c, component neutron i j l a b c ≠ 0) := by
  unfold neutron
  rw [← protonLit_eq]
  decide +kernel

theorem upper :
    vec (fun _ _ _ => 1) ≠ 0 ∧
    sym (fun _ _ _ => 1) = (1 : ℂ) • (fun _ _ _ => 1 : Fibre) := by
  constructor
  · intro h
    have t := congrFun h (true,true,true)
    simp [vec] at t
  · funext a b c
    norm_num [sym]

/-- Moving the flavour with the spin leaves the same colour minus
for all three states in a symmetric spatial orbital. -/
theorem full_swap (v : Vec)
    (h : v = proton ∨ v = neutron ∨ v = ket3 0 0 0) :
    swapFull 0 1 v = v ∧ swapFull 1 2 v = v ∧ swapFull 0 2 v = v := by
  rcases h with rfl | rfl | rfl
  · rw [← protonLit_eq]; decide +kernel
  · unfold neutron; rw [← protonLit_eq]; decide +kernel
  · decide +kernel

/-- Separate spin turns are supplied instead of the joint swaps in mixed. -/
def spin (k : ℝ) : Matrix Spins Spins ℂ :=
  ((k : ℂ)/2) • ((3 : ℂ) • (1 : Matrix Spins Spins ℂ) +
    pull (fun (i,j,l) => (j,i,l)) + pull (fun (i,j,l) => (i,l,j)) +
    pull (fun (i,j,l) => (l,j,i)))

theorem separate (n : Nucleon) (q : Quark → E8Action.Execution.MovingRecord.LightParams) (c k : ℝ) (hc : c ≠ 0)
    (f : Fibre) (hf : vec f ≠ 0) (s : ℂ) (hs : sym f = s • f) :
    Held (both (HeldNucleon.total n q c) (spin k)) (rate n q c + k * (3/2 : ℂ) * (1+s))
      (pair (state n q) (vec f)) (fun x => decide (x.1.2.2.2.1 = 0)) := by
  apply (nucleon_held n q c hc HeldNucleon.split.1 HeldNucleon.split.2).left hf
  funext ⟨i,j,l⟩
  have t := generator f i j l
  rw [hs] at t
  simp only [spin, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, pull_at, vec] at t ⊢
  linear_combination (k : ℂ) * t

/-- Two entries of the generator read the colour-only and joint channels.
The two incoming spins differ. -/
theorem distinguish (c k : ℝ) :
    let A := both ((c : ℂ) • exchange) (spin k)
    let x : X := ((0,1,2),false,true,true)
    let y : X := ((1,0,2),false,true,true)
    let z : X := ((1,0,2),true,false,true)
    A x y = c ∧ A x z = 0 ∧ mixed k x y = 0 ∧ mixed k x z = -(k : ℂ)/2 := by
  norm_num [both, exchange, mixed, pull, Matrix.one_apply, Matrix.kroneckerMap_apply]
  ring

/-! ## What the roots of E8 say -/

/-- **One root does not change colour and spacetime.** Coordinates are doubled, so a root has the norm `8`. `x` is the spacetime part and `y` the internal part.
A step from the colour `b` to `a` is `2` at `a` and `−2` at `b`. -/
theorem no_joint_root (x y : Fin 4 → ℤ) (root : ∑ i, x i ^ 2 + ∑ i, y i ^ 2 = 8) {a b : Fin 4} (ne : a ≠ b)
    (gain : y a = 2) (loss : y b = -2) : x = 0 := by
  have h : ∑ i ∈ ({a, b} : Finset (Fin 4)), y i ^ 2 ≤ ∑ i, y i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  rw [Finset.sum_pair ne, gain, loss] at h
  have z : ∑ i, x i ^ 2 = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext i
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 z i (Finset.mem_univ i))

/-- If nothing changes colour and spin together, the one term has no strength. -/
theorem one_term_is_none (k : ℝ) (apart : mixed k ((0,1,2),false,true,true) ((1,0,2),true,false,true) = 0) : k = 0 := by
  have h := (distinguish 0 k).2.2.2
  rw [apart] at h
  have : (k : ℂ) = 0 := by linear_combination 2 * h
  exact_mod_cast this

open E8Action.ClockAlignment E8Action.ClockRing in
/-- **Each internal root moves the clock, and a pair of opposite ones does not.** -/
theorem only_in_pairs : ∀ r ∈ internalRoots, clockReading r ≠ 0 ∧ clockReading r + clockReading (-r) = 0 :=
  fun r h => ⟨internalRoots_not_silent r h, by rw [clockReading_neg, add_neg_cancel]⟩

end HadronAction.ColourSpin
