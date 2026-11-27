import PMKAutomaton.AutonomousCensus

/-!
# A conditional obstruction to local at-rest mass normalization

Two static-marker one-packet programs have marker separations 12 and 20 on
the 43-ring. Their returns take 24 and 40 ticks, respectively, with two
reversals and zero displacement. Their reversal averages are 43/12 and 43/20.

They have exactly the same multiset of five-site neighbourhoods. Therefore
EVERY homogeneous additive radius-two density has the same sum on both.
No such density can equal the two different reversal averages. This rules
out the stronger normalization on all these at-rest joint patterns, even
before requiring density conservation. It does not rule out a conserved
energy with a different normalization, a nonlocal quantity, or a restriction
to another admitted state family. It is not a choice of physical energy.
-/
noncomputable section
namespace PMKAutomaton.LocalMassObstruction
open PMKAutomaton.AutonomousRing

def trapped (gap : Fin 43) : OnePacket 43 :=
  ((4,false),fun x => decide (x = 0 ∨ x = gap))

def neighbourhood {A : Type*} (s : Fin 43 → A) (x : Fin 43) : Fin 5 → A :=
  fun j => s (x + ⟨j.val,by omega⟩)

def words {A : Type*} (s : Fin 43 → A) : Multiset (Fin 5 → A) :=
  (Finset.univ : Finset (Fin 43)).val.map (neighbourhood s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_neighbourhood_multisets : words (embed (trapped 12)) = words (embed (trapped 20)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trapped_returns : ∀ b,
    (packetStep (explicitRule 0 b))^[24] (trapped 12) = trapped 12 ∧
      nativeReversals (explicitRule 0 b) (trapped 12) 24 = 2 ∧
      displacement (explicitRule 0 b) (trapped 12) 24 = 0 ∧
    (packetStep (explicitRule 0 b))^[40] (trapped 20) = trapped 20 ∧
      nativeReversals (explicitRule 0 b) (trapped 20) 40 = 2 ∧
      displacement (explicitRule 0 b) (trapped 20) 40 = 0 := by decide +kernel

def densitySum {A : Type*} (density : (Fin 5 → A) → ℚ) (s : Fin 43 → A) : ℚ :=
  ∑ x, density (neighbourhood s x)

theorem all_density_sums_equal (density : (Fin 5 → Site) → ℚ) :
    densitySum density (embed (trapped 12)) = densitySum density (embed (trapped 20)) := by
  have h := congrArg (fun m : Multiset (Fin 5 → Site) => (m.map density).sum) equal_neighbourhood_multisets
  simpa [words,Multiset.map_map,densitySum,Finset.sum] using h

/-- Applies only if both at-rest joint patterns must have energy equal to
reversal average. It is not an unconditional no-energy theorem. -/
theorem no_joint_turn_normalization :
    ¬ ∃ density : (Fin 5 → Site) → ℚ,
      densitySum density (embed (trapped 12)) = 43/12 ∧
      densitySum density (embed (trapped 20)) = 43/20 := by
  rintro ⟨density,h12,h20⟩
  have he := all_density_sums_equal density
  rw [h12,h20] at he
  norm_num at he

end PMKAutomaton.LocalMassObstruction
