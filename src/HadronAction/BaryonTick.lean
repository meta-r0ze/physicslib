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

/-- With a contrary spectator the same up-up pair need not be a
phase mode. The reflected state has a nonzero exchanged component. -/
theorem spectator :
    let v : Fibre := fun a b c => if (!a && !b && c) then 1 else 0
    spinStep true v false false true = 1/3 ∧
    spinStep true v true false false = -2/3 ∧
    spinStep false v true false false = 0 := by
  norm_num [spinStep]

end HadronAction.BaryonTick
