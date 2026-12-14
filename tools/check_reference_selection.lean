import ParticleAction.NodeReferenceSelection
import Lean

open Matrix

-- Empty amplitudes are robust for every U; nonzero content is a separate admission.
example (U : Matrix (Fin 3) (Fin 3) ℂ) (φ : Fin 3 → ℂ) :
    U *ᵥ (fun c => φ c * 0) = (fun c => φ c * 0) := by
  simp only [mul_zero]
  exact Matrix.mulVec_zero U

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := [``ParticleAction.NodeReferenceSelection.singleton_price,
    ``ParticleAction.NodeReferenceSelection.large_support_price,
    ``ParticleAction.NodeReferenceSelection.singleton_strictly_cheaper,
    ``ParticleAction.NodeReferenceSelection.selected_support_singleton,
    ``ParticleAction.NodeReferenceSelection.singleton_amplitude,
    ``ParticleAction.NodeReferenceSelection.fixed_singleton_one_class,
    ``ParticleAction.NodeReferenceSelection.forward_reference_order_count]
  for name in names do
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  for mod in env.allImportedModuleNames do
    if ["ParticleFlavor", "ParticleConstants", "ParticleTransitions", "Hadron", "PMAtoms", "PMCosmology"].any
        (fun p => mod.toString.startsWith p) then
      throwError "Later-library import {mod}"
  logInfo m!"Reference selection: {names.length} declarations use only standard axioms; no later imports"
