import PMAction.SpinorVertex

/-!
# The Ward–Takahashi identity summed over a loop

`SpinorVertex.propagator_ward` is exact at each loop momentum: a photon of momentum `q`
inserted in a wall line is the difference of that line at the two momenta. This module sums it
over any finite set of loop momenta with any photon weights (the substrate's torus modes,
`StateCounting.modes`, are such a set; so is any truncation of them). Nothing is taken from the
continuum.

* `selfEnergy`: the one-loop self-energy on the substrate, `Σ_ℓ w(ℓ) A S(k + ℓ) B`, with the two
  photon insertions `A`, `B` and the photon weight `w`.
* `vertex`: the same loop with the vertex `Γ(k + ℓ, q)` (`SpinorVertex.contracted`) inserted on
  the charged line.
* `loop_ward`: `vertex k q = selfEnergy (k + q) − selfEnergy k`, exactly, at finite spacing and
  finite volume.

**What it settles.** `ContactRunning.ward_combination` weights the vertex exchange `−W` against
the self-energies' `W`. That weight is this identity: the contracted vertex is the difference of
the self-energies, so its log part is the self-energy's log part with the opposite sign once the
log part is proportional to the vertex matrix (D₄ isotropy, `LeadingLog.averaged_propagator`).
The cancellation `Z₁ = Z₂` therefore holds on the substrate sum itself, before any limit, and
the UV log of the decay's current (`ContactRunning.contactCoefficient`, `MuonRadiativeLog`)
cancels by this identity rather than by a continuum argument.
-/

noncomputable section
namespace PMAction.LoopWard
open Matrix PMAction.SpinorVertex PMAction.ConcreteFermion

/-- The one-loop self-energy on the substrate: the charged line's propagator between two photon
insertions, summed over loop momenta with photon weight `w`. -/
def selfEnergy (Ls : Finset (Fin 3 → ℝ)) (w : (Fin 3 → ℝ) → ℂ) (A B : Spin) (z : ℂ) (δ : ℝ)
    (k : Fin 3 → ℝ) : Spin :=
  ∑ l ∈ Ls, w l • (A * prop z (k + l) δ * B)

/-- The one-loop vertex: the same loop with the conserved vertex `Γ(k + ℓ, q)` inserted. -/
def vertex (Ls : Finset (Fin 3 → ℝ)) (w : (Fin 3 → ℝ) → ℂ) (A B : Spin) (z : ℂ) (δ : ℝ)
    (k q : Fin 3 → ℝ) : Spin :=
  ∑ l ∈ Ls, w l • (A * prop z (k + l + q) δ * contracted (k + l) q * prop z (k + l) δ * B)

/-- **The Ward–Takahashi identity for the loop, exact.** Summed over any loop momenta with any
photon weights, the vertex contracted with `q` is the difference of the self-energies. -/
theorem loop_ward (Ls : Finset (Fin 3 → ℝ)) (w : (Fin 3 → ℝ) → ℂ) (A B : Spin) (z : ℂ)
    (δ : ℝ) (k q : Fin 3 → ℝ)
    (hA : ∀ l ∈ Ls, IsUnit (z • (1 : Spin) - block (k + l + q) δ).det)
    (hB : ∀ l ∈ Ls, IsUnit (z • (1 : Spin) - block (k + l) δ).det) :
    vertex Ls w A B z δ k q = selfEnergy Ls w A B z δ (k + q) - selfEnergy Ls w A B z δ k := by
  unfold vertex selfEnergy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := propagator_ward z (k + l) q δ (hA l hl) (hB l hl)
  have e : k + q + l = k + l + q := by abel
  rw [e, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← h]
  simp only [Matrix.mul_assoc]

end PMAction.LoopWard
