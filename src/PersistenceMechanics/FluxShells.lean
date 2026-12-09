import PersistenceMechanics.PillarNecessity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An isolated source pays for every shell around it

Gauss's law, read on a lattice: every closed surface around a charge is crossed by flux. Take
disjoint shells of links around a source (`shell n`), and suppose:

* (Gauss) every shell has a link carrying flux (`hgauss`). This follows from the centre charge
  (`gauss_center`): inside a shell the interior links cancel, so a source of nonzero centre charge
  (a quark's triality) forces a shell link of nonzero charge;
* (floor) a link carrying flux costs at least `c > 0` more than the vacuum (`hfloor`), and no link
  costs less than the vacuum (`hnn`).

Then the first `N` shells cost at least `c N` (`shells_cost`). An isolated source (no partner inside
any shell) has every shell, so its maintained field costs more than any bound (`shells_unbounded`).
A record that must pay for that field each tick has demand above any finite intake, so it fails
Capacity and does not persist (`isolated_source_not_persists`). Read the other way
(`persisting_source_no_floor`): a source that persists while paying for its field has flux links
as cheap as any `c > 0`, so its flux has no floor. A source with a partner inside some
shell is not isolated: past the partner the net charge is zero and no shell need carry flux.

The floor is the discrete-price condition of `FloorSelection`: with flux in discrete units (a link
carries a nontrivial representation or none), the cost of carrying is at least the smallest
nonzero unit. Whether the vacuum is flux-free enough for the floor to hold relative to it is a
property of the gauge coupling (strong coupling: yes). Substrate-independent.
-/

namespace PersistenceMechanics.FluxShells

variable {L : Type*} [DecidableEq L]

/-- **The first `N` shells cost at least `c N`.** -/
theorem shells_cost (cost : L → ℝ) (shell : ℕ → Finset L) (hdisj : Pairwise (Function.onFun Disjoint shell))
    (carries : L → Prop) (hgauss : ∀ n, ∃ l ∈ shell n, carries l) (c : ℝ)
    (hfloor : ∀ l, carries l → c ≤ cost l) (hnn : ∀ l, 0 ≤ cost l) (N : ℕ) :
    c * N ≤ ∑ l ∈ (Finset.range N).biUnion shell, cost l := by
  classical
  rw [Finset.sum_biUnion (hdisj.set_pairwise _)]
  have h : ∀ n ∈ Finset.range N, c ≤ ∑ l ∈ shell n, cost l := by
    intro n _
    obtain ⟨l, hl, hc⟩ := hgauss n
    exact (hfloor l hc).trans
      (Finset.single_le_sum (f := cost) (fun i _ => hnn i) hl)
  calc c * N = ∑ _n ∈ Finset.range N, c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

/-- **An isolated source's field costs more than any bound.** -/
theorem shells_unbounded (cost : L → ℝ) (shell : ℕ → Finset L)
    (hdisj : Pairwise (Function.onFun Disjoint shell)) (carries : L → Prop)
    (hgauss : ∀ n, ∃ l ∈ shell n, carries l) (c : ℝ) (hc : 0 < c)
    (hfloor : ∀ l, carries l → c ≤ cost l) (hnn : ∀ l, 0 ≤ cost l) (B : ℝ) :
    ∃ N : ℕ, B < ∑ l ∈ (Finset.range N).biUnion shell, cost l := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / c)
  refine ⟨N, lt_of_lt_of_le ?_ (shells_cost cost shell hdisj carries hgauss c hfloor hnn N)⟩
  rw [div_lt_iff₀ hc] at hN
  linarith

/-- **A record that maintains an isolated source's field each tick does not persist**: its demand is
at least `c N` for every `N`, above any intake (Capacity). -/
theorem isolated_source_not_persists {E : Type*} [NormedAddCommGroup E] {P : Type*}
    [PillarNecessity.ProtocolReading P] (m : PillarNecessity.Model E P) (c : ℝ) (hc : 0 < c)
    (hdemand : ∀ N : ℕ, c * N ≤ m.demand) : ¬ PillarNecessity.Persists m := by
  intro hp
  have hcap := PillarNecessity.capacity_necessary m hp
  obtain ⟨N, hN⟩ := exists_nat_gt (m.intake / c)
  rw [div_lt_iff₀ hc] at hN
  have := hdemand N
  unfold PillarNecessity.Capacity at hcap
  linarith

/-- **A persisting source forces its flux to have no floor.** A record that persists while paying
for every shell around a source (Gauss on every shell, nonnegative costs) has, for every `c > 0`, a
flux-carrying link costing less than `c`. Contrapositive of `isolated_source_not_persists`: an
unconfined charge needs a gapless flux carrier. -/
theorem persisting_source_no_floor {E : Type*} [NormedAddCommGroup E] {P : Type*}
    [PillarNecessity.ProtocolReading P] (m : PillarNecessity.Model E P)
    (hp : PillarNecessity.Persists m) (cost : L → ℝ) (shell : ℕ → Finset L)
    (hdisj : Pairwise (Function.onFun Disjoint shell)) (carries : L → Prop)
    (hgauss : ∀ n, ∃ l ∈ shell n, carries l) (hnn : ∀ l, 0 ≤ cost l)
    (hdemand : ∀ N : ℕ, ∑ l ∈ (Finset.range N).biUnion shell, cost l ≤ m.demand) (c : ℝ)
    (hc : 0 < c) : ∃ l, carries l ∧ cost l < c := by
  by_contra h
  push Not at h
  exact isolated_source_not_persists m c hc
    (fun N => (shells_cost cost shell hdisj carries hgauss c h hnn N).trans (hdemand N)) hp

/-- **Gauss's law from the centre charge.** Inside a closed shell, a gauge-invariant state has
total centre charge zero. Each interior link has both ends inside and contributes `a - a = 0`; the
shell's links contribute their charges `bdry l`. So a source of nonzero charge forces a shell link
of nonzero charge, i.e. one carrying a nontrivial representation. -/
theorem gauss_center {G : Type*} [AddCommGroup G] {ι κ : Type*} (s : Finset ι) (b : Finset κ)
    (src : G) (inner : ι → G) (bdry : κ → G)
    (hinv : src + ∑ i ∈ s, (inner i - inner i) + ∑ l ∈ b, bdry l = 0) (hsrc : src ≠ 0) :
    ∃ l ∈ b, bdry l ≠ 0 := by
  simp only [sub_self, Finset.sum_const_zero, add_zero] at hinv
  by_contra h
  push Not at h
  rw [Finset.sum_eq_zero h, add_zero] at hinv
  exact hsrc hinv

end PersistenceMechanics.FluxShells
