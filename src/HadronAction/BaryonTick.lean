import HadronAction.NucleonSpin
import E8Action.ColourSinglet

/-! Two admissible spin actions on a common singlet refresh.
The common orbital and symmetric spin-flavour sector are those of
AxialCount. CarrierStatistics.exchange_is_minus_one assumes the
relative-turn interpretation. Here the permutation sign is checked
on the states themselves. Neither gate is selected as the dynamics. -/
noncomputable section
namespace HadronAction.BaryonTick
open E8Action.ColourSinglet HadronSubstrate.AxialCount HadronSubstrate.SpinFlavor

/-- One spin fibre at fixed flavours and positions. -/
abbrev Fibre := Bool → Bool → Bool → ℂ

/-- Two common axis interchanges give an even colour refresh. -/
def rotate (a : Fin 3) := Equiv.swap 0 1 (Equiv.swap 1 2 a)

theorem colour_laws (a b c : Fin 3) :
    eps3 (rotate a) (rotate b) (rotate c) = eps3 a b c ∧
    eps3 b a c = -eps3 a b c ∧ eps3 a c b = -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [rotate, Equiv.swap_apply_def, eps3]

/-- The two adjacent transpositions generate all carrier permutations.
Their spin-flavour signs are positive, so colour supplies the minus. -/
theorem carrier_symmetry :
    swapFull 0 1 proton = proton ∧ swapFull 1 2 proton = proton ∧
    swapFull 0 1 neutron = neutron ∧ swapFull 1 2 neutron = neutron := by
  unfold neutron
  rw [← protonLit_eq]
  decide +kernel

/-- Reflect the cyclically invariant spin component or leave it alone.
On three binary spins the cyclic average is the symmetric projector.
The factor two is the reflection formula, with no price input. -/
def spinStep (reflect : Bool) (v : Fibre) : Fibre := fun a b c =>
  if reflect then v a b c - 2 * ((v a b c + v b c a + v c a b) / 3) else v a b c

theorem reversible (r : Bool) : Function.Involutive (spinStep r) := by
  intro v
  funext a b c
  cases r <;> simp [spinStep]
  ring

/-- Each orbit preserves its norm, including the constant triples. -/
theorem orbit_norm (r : Bool) (v : Fibre) (a b c : Bool) :
    let w := spinStep r v
    star (w a b c) * w a b c + star (w b c a) * w b c a + star (w c a b) * w c a b =
    star (v a b c) * v a b c + star (v b c a) * v b c a + star (v c a b) * v c a b := by
  cases r <;> simp [spinStep]
  ring

/-- Spin dynamics commute with carrier relabelling, even when the
flavour fibre at the transposed labels differs from this one. -/
theorem covariant (r : Bool) (v : Fibre) :
    spinStep r (fun a b c => v b a c) = (fun a b c => spinStep r v b a c) ∧
    spinStep r (fun a b c => v a c b) = (fun a b c => spinStep r v a c b) := by
  constructor <;> funext a b c <;> cases r <;> simp [spinStep] <;> ring

/-- The gate reads three local payloads. The whole supplies no input. -/
def tick (r : Bool) (ψ : Fin 3 → Fin 3 → Fin 3 → Fibre) :=
  fun a b c => spinStep r (ψ (rotate a) (rotate b) (rotate c))

/-- All colour components evolve with one spin amplitude. -/
theorem on_singlet (r : Bool) (v : Fibre) (a b c : Fin 3) :
    tick r (fun i j k => eps3 i j k • v) a b c = eps3 a b c • spinStep r v := by
  dsimp only [tick]
  rw [(colour_laws a b c).1]
  funext i j k
  cases r <;> simp [spinStep]
  ring

/-- A spin-zero pair is fixed for either choice and either spectator. -/
theorem zero_pair (r : Bool) (v : Fibre) (h : ∀ a b c, v b a c = -v a b c) :
    spinStep r v = v := by
  have d (a c) : v a a c = 0 := by linear_combination (h a a c) / 2
  funext a b c
  cases r <;> cases a <;> cases b <;> cases c <;>
    simp [spinStep, d, h false true]

/-- Restrict the existing 64 amplitudes to a fixed flavour triple. -/
def component (v : Vec) (i j k a b c : Bool) : ℚ :=
  get v (i.toNat + 2*a.toNat + 4*(j.toNat + 2*b.toNat) + 16*(k.toNat + 2*c.toNat))

/-- Both choices fix the entire nucleon spin-flavour vector. -/
theorem nucleon_phase (r : Bool) (v : Vec) (hv : v = proton ∨ v = neutron)
    (i j k : Bool) :
    let f : Fibre := fun a b c => component v i j k a b c
    spinStep r f = f := by
  have hz : ∀ i j k a b c, component v i j k a b c + component v i j k b c a +
      component v i j k c a b = 0 := by
    rcases hv with rfl | rfl
    · rw [← protonLit_eq]
      decide +kernel
    · unfold neutron
      rw [← protonLit_eq]
      decide +kernel
  intro f
  funext a b c
  have h : f a b c + f b c a + f c a b = 0 := by
    dsimp [f]
    exact_mod_cast hz i j k a b c
  simp [spinStep, h]

/-- Fully aligned states distinguish the two ticks, with signs + and −. -/
theorem aligned (v : Fibre) (h : ∀ a b c, v a b c = v b c a) :
    spinStep false v = v ∧ spinStep true v = -v := by
  refine ⟨rfl, ?_⟩
  funext a b c
  simp only [spinStep, ite_true, Pi.neg_apply]
  rw [← h b c a, ← h a b c]
  ring

section
variable (U : Fibre →ₗ[ℂ] Fibre) (z : ℂ)
    (h12 : ∀ v : Fibre, (∀ a b c, v b a c = -v a b c) → U v = v)
    (h23 : ∀ v : Fibre, (∀ a b c, v a c b = -v a b c) → U v = v)
    (hs : ∀ v : Fibre, (∀ a b c, v a b c = v b c a) → U v = z • v)
include h12 h23 hs

/-- Exact classification on one flavour fibre. Fixing singlets on
overlapping pairs kills the change on their span. The only remaining
input is the multiplier on the symmetric sector, if scalar there. -/
theorem action_forced (v : Fibre) (a b c : Bool) :
    U v a b c = v a b c + (z - 1) * ((v a b c + v b c a + v c a b) / 3) := by
  let D := U - LinearMap.id
  have fix (w : Fibre) (h : U w = w) : D w = 0 := by simp [D, h]
  have s12 (w : Fibre) : D (fun i j k => w j i k) = D w := by
    rw [← sub_eq_zero, ← map_sub]
    apply fix
    apply h12
    intro i j k
    simp
  have s23 (w : Fibre) : D (fun i j k => w i k j) = D w := by
    rw [← sub_eq_zero, ← map_sub]
    apply fix
    apply h23
    intro i j k
    simp
  let u : Fibre := fun i j k => v j k i
  let w : Fibre := fun i j k => v k i j
  have hu : D u = D v := (s12 (fun i j k => v i k j)).trans (s23 v)
  have hw : D w = D v := (s23 (fun i j k => v j i k)).trans (s12 v)
  have e : D (v + u + w) = z • (v + u + w) - (v + u + w) := by
    change U (v + u + w) - (v + u + w) = _
    rw [hs]
    intro i j k
    simp only [Pi.add_apply, u, w]
    ring
  rw [map_add, map_add, hu, hw] at e
  have eq := congrFun (congrFun (congrFun e a) b) c
  simp only [D, LinearMap.sub_apply, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, u, w] at eq
  linear_combination eq / 3

/-- Up-up-down at fixed flavour labels, used to probe exchange. -/
def probe : Fibre := fun a b c => if (!a && !b && c) then 1 else 0

/-- One off-diagonal amplitude determines the entire action.
A gate leaving the third spin untouched has zero such amplitude. -/
theorem action_from_probe :
    z = 1 + 3 * U probe true false false ∧
    (U = LinearMap.id ↔ U probe true false false = 0) := by
  have e := action_forced U z h12 h23 hs probe true false false
  norm_num [probe] at e
  have hz : z = 1 + 3 * U probe true false false := by
    linear_combination -3 * e
  refine ⟨hz, ?_⟩
  constructor
  · rintro rfl
    simp [probe]
  · intro h
    rw [h, mul_zero, add_zero] at hz
    apply LinearMap.ext
    intro v
    funext a b c
    rw [action_forced U z h12 h23 hs, hz]
    simp

/-- One output row with only one possible input excludes a split
between two incoming spin amplitudes. -/
theorem single_input (a b c : Bool) (w : ℂ)
    (row : ∀ v, U v true false false = w * v a b c) :
    U = LinearMap.id := by
  apply (action_from_probe U z h12 h23 hs).2.mpr
  let other : Fibre := fun i j k => probe k i j
  have eq : U probe true false false = U other true false false := by
    rw [action_forced U z h12 h23 hs, action_forced U z h12 h23 hs]
    norm_num [other,probe]
  by_cases h : probe a b c = 0
  · rw [row,h,mul_zero]
  · have ho : other a b c = 0 := by
      cases a <;> cases b <;> cases c <;> simp [other,probe] at *
    rw [eq,row,ho,mul_zero]

/-- Allow arbitrary coherent colour, port and link amplitudes.
A permutation with phases cannot mix spin if the final auxiliary
state factors back out for every spin input. The output auxiliary
state may differ from its input. -/
theorem permutation_rigidity {A : Type*}
    (input output : A → ℂ) (hne : output ≠ 0)
    (p : Equiv.Perm (A × Bool × Bool × Bool)) (phase : A × Bool × Bool × Bool → ℂ)
    (word : ∀ (v : Fibre) (x : A × Bool × Bool × Bool),
      output x.1 * U v x.2.1 x.2.2.1 x.2.2.2 =
      phase x * (input (p x).1 * v (p x).2.1 (p x).2.2.1 (p x).2.2.2)) :
    U = LinearMap.id := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change output i ≠ 0 at hi
  let x := (i,true,false,false)
  apply single_input U z h12 h23 hs (p x).2.1 (p x).2.2.1 (p x).2.2.2
    ((phase x * input (p x).1) / output i)
  intro v
  apply mul_left_cancel₀ hi
  rw [← mul_assoc, mul_div_cancel₀ _ hi, mul_assoc]
  exact word v x

end

/-- With a contrary spectator the same up-up pair need not be a
phase mode. The reflected state has a nonzero exchanged component. -/
theorem spectator :
    let v := probe
    spinStep true v false false true = 1/3 ∧
    spinStep true v true false false = -2/3 ∧
    spinStep false v true false false = 0 := by
  norm_num [spinStep, probe]

end HadronAction.BaryonTick
