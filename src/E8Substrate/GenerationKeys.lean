import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Canonical D4 glue group, nonzero generation keys and their existing index chart.
The chart is the EP/KA placed order. Which key is which charged-lepton row is a lattice
fact, not a chart choice: `ParticleAction.MassHop.ladder_order` (key `(1,0)` = e, `(0,1)` = mu, `(1,1)` = tau;
`RowTemplate.leptonRowOf`).
Omitted-class indices are a cyclic reindexing, not a second generation type. -/
namespace E8Substrate
abbrev Glue := ZMod 2 × ZMod 2
abbrev Generation := {k : Glue // k ≠ 0}
namespace Generation

def key (i : Fin 3) : Generation :=
 (![⟨(0,1), by decide⟩, ⟨(1,0), by decide⟩, ⟨(1,1), by decide⟩] : Fin 3 → Generation) i

def index (g : Generation) : Fin 3 :=
 if g.1 = (0,1) then 0 else if g.1 = (1,0) then 1 else 2

def omittedIndex (g : Fin 3) : Fin 3 := g-1

def packetToKey (o : Fin 3) : Generation := key (o+1)

theorem card : Fintype.card Generation=3 := by decide

theorem index_bijective : Function.Bijective index := by decide

theorem key_index : ∀ g,index (key g)=g := by decide +kernel

noncomputable def keyEquiv : Fin 3 ≃ Generation := Equiv.ofBijective key (by decide +kernel)

end Generation
end E8Substrate
