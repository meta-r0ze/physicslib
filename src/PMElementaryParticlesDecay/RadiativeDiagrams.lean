import PMElementaryParticlesDecay.RadiativeDispersion
import PMElementaryParticlesDecay.RadiativeFactor
import PMElementaryParticlesDecay.MuonAmplitude

/-!
# Regulated vertex and real-photon integrands

These are continuum Feynman-gauge formulae from the integrand tool, written in
PMAction's canonical Dirac basis (`VATrace.g`, `L`, `sl`), parent mass one.
The common photon-mass regulator is `lam`. Their physical identification with
the E8 leading integrand remains named, as do basis transport from the tool and
the inclusive measure. No new value is defined from them.

`virtualRate` includes the vertex, finite -2 tree subtraction, half the muon
self-energy and half the electron self-energy. `realRate` uses the same regulator
and its actual phase-space threshold. The expressions are definitions, not
claims that the singular boundary integrals converge. `vertexDenominator_pos`
proves interior non-singularity, and `electron_half_log` extracts the electron
logarithm exactly. Cancellation of ALL regulator-dependent terms, existence
of the inclusive limit and identification with F1 remain open. In particular
one must not insert a compensating log by definition to claim cancellation.
-/
noncomputable section
namespace PMElementaryParticlesDecay.RadiativeDiagrams
open Matrix PMAction PMAction.ConcreteFermion
open PMAction.VATrace (g L sl η)
open MuonAmplitude (cplx)

/-- Dirac adjoint of a matrix insertion, distinct from the spinor covector bar. -/
def diracAdjoint (A : Spin) : Spin := g 0 * Aᴴ * g 0

/-- The unnormalised V-A insertion of the existing contact current. -/
def current (a : Fin 4) : Spin := g a * L

def parent : Fin 4 → ℝ := ![1,0,0,0]
def treeDaughter (y : ℝ) : Fin 4 → ℝ := ![(1-y)/2,0,0,(1-y)/2]

/-- Lower-index transverse tensor, before its pair-shell normalization. -/
def transverse (y : ℝ) (q : Fin 4 → ℝ) (a b : Fin 4) : ℂ :=
  -(if a=b then η a else 0) + (η a * (q a : ℂ)) * (η b * (q b : ℂ)) / (y : ℂ)

/-- Interference of an insertion with the tree current. -/
def treeTrace (y : ℝ) (A : Fin 4 → Spin) : ℝ :=
  (∑ a, ∑ b, transverse y (parent - treeDaughter y) a b *
    (sl (cplx (treeDaughter y)) * A a * (sl (cplx parent) + 1) *
      diracAdjoint (current b)).trace).re

/-- The tool's Feynman-parameter denominator on u,v >= 0, u+v <= 1. -/
def vertexDenominator (y lam u v : ℝ) : ℝ :=
  v^2 + u*v*(1-y) + (1-u-v)*lam^2

/-- Numerator after combining the two fermion denominators. -/
def vertexNumerator (y u v : ℝ) (a : Fin 4) : Spin :=
  let A := (1-u) • treeDaughter y - v • parent
  let B := (-u) • treeDaughter y + (1-v) • parent
  (-2 : ℂ) • (sl (cplx B) * g a * sl (cplx A) * L) +
    (4 * (A a : ℂ)) • (1 + gamma)

/-- Matrix-valued regulated vertex integrand, including the Feynman factor two. -/
def vertexKernel (y lam u v : ℝ) (a : Fin 4) : Spin :=
  (2 : ℂ) • (((-Real.log (vertexDenominator y lam u v) : ℝ) : ℂ) • current a -
    ((1 / (2*vertexDenominator y lam u v) : ℝ) : ℂ) • vertexNumerator y u v a)

/-- Regulated electron self-energy used by the tool. -/
def electronSelfEnergy (lam : ℝ) : ℝ := Real.log (lam^2) + 1/2

/-- Virtual relative correction in units alpha/(2 pi). Integrability is still open. -/
def virtualRate (y lam : ℝ) : ℝ :=
  ((∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..(1-u), treeTrace y (vertexKernel y lam u v)) -
    2*treeTrace y current) / treeTrace y current +
    (RadiativeIntegrals.muonSelfEnergy lam + electronSelfEnergy lam)/2

/-- Physical real-photon momentum and daughter energy at a fixed angle cosine c. -/
def photon (lam w : ℝ) : Fin 4 → ℝ := ![w,0,0,Real.sqrt (w^2-lam^2)]
def realEnergy (y lam w c : ℝ) : ℝ :=
  (1+lam^2-y-2*w)/(2*(1-w+Real.sqrt (w^2-lam^2)*c))
def realDaughter (y lam w c : ℝ) : Fin 4 → ℝ :=
  let E := realEnergy y lam w c
  ![E,E*Real.sqrt (1-c^2),0,E*c]

/-- Both external emission diagrams, with the same massive-photon regulator. -/
def emission (lam : ℝ) (pe k : Fin 4 → ℝ) (a rho : Fin 4) : Spin :=
  ((1 / (2*MuonRate.mdot pe k + lam^2) : ℝ) : ℂ) •
    (g rho * sl (cplx (pe+k)) * current a) +
  ((1 / (lam^2-2*k 0) : ℝ) : ℂ) •
    (current a * (sl (cplx (parent-k)) + 1) * g rho)

/-- Squared real-emission trace and phase-space Jacobian. -/
def realKernel (y lam w c : ℝ) : ℝ :=
  let pe := realDaughter y lam w c
  let k := photon lam w
  let E := realEnergy y lam w c
  let jac := E * Real.sqrt (w^2-lam^2) / (1-w+Real.sqrt (w^2-lam^2)*c)
  jac * (∑ rho, ∑ a, ∑ b, -η rho * transverse y (parent-pe-k) a b *
    (sl (cplx pe) * emission lam pe k a rho * (sl (cplx parent)+1) *
      diracAdjoint (emission lam pe k b rho)).trace).re

/-- Real relative rate; no massive photon is emitted above the kinematic threshold. -/
def realRate (y lam : ℝ) : ℝ :=
  if lam < 1-Real.sqrt y then
    (∫ w in lam..((1+lam^2-y)/2), ∫ c in (-1:ℝ)..1, realKernel y lam w c) /
      (((1-y)/2) * treeTrace y current)
  else 0

/-- The inclusive regulated input for the dispersive electron-loop functional. -/
def massivePhotonRate (lam : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, RadiativeFactor.F0 y * (virtualRate y lam + realRate y lam)

/-- The vertex has no denominator zero in the open Feynman simplex. -/
theorem vertexDenominator_pos {y lam u v : ℝ} (hy : y < 1) (hl : 0 < lam)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v < 1) :
    0 < vertexDenominator y lam u v := by
  have h0 : 0 ≤ u*v*(1-y) := mul_nonneg (mul_nonneg hu hv) (by linarith)
  have h1 : 0 < (1-u-v)*lam^2 := mul_pos (by linarith) (sq_pos_of_pos hl)
  unfold vertexDenominator
  nlinarith [sq_nonneg v]

/-- Exact logarithm in the electron half-self-energy, not an inclusive cancellation. -/
theorem electron_half_log (lam : ℝ) :
    electronSelfEnergy lam / 2 = Real.log lam + 1/4 := by
  unfold electronSelfEnergy
  rw [Real.log_pow]
  ring

end PMElementaryParticlesDecay.RadiativeDiagrams
