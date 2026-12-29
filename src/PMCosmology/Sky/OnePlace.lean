import PMCosmology.Sky.Flow

/-!
# Did all nodes start at one place?

The growth of the distances asks for a start at one place. Is this a premise of its own? **No.** It follows for nodes that keep their steps, if the sky is even.

**Even** means: what one node sees of another depends only on the difference of their places, and it is the same for each node that looks. Each parts from the other along the line between them.
* `even_is_one_law`: then there is one rate `H` for all, and the difference of the steps is `H` times the difference of the places.
* `one_place`: then all nodes that keep their steps were at one place, at the time `1/H` before.

So to give up the one place means to give up that the sky is even, or that the steps are kept. Then we would be at a special place, and the sky at each distance could be anything. Such a sky fits what one wants, and says nothing.

**What this leaves of the misfit with the sky** (OVERVIEW, Against the data). An even sky in which nothing speeds up does not fit, whatever its amount of matter, its bend or its start: matter that only pulls, any arrangement of it, the law of shares, and flat or less bent slices were all tried. **So the misfit is with the account itself, on which things only move apart, and not with a side premise.** `EvenSky` has the other one.
-/

noncomputable section
namespace PMCosmology.OnePlace
open E8Transitions

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **An even sky has one rate.** `v` is the step of the node at each place, `f` what is seen, and `c` how fast along the line. There are at least two directions. -/
theorem even_is_one_law {v f : W → W} (same : ∀ x y, v x - v y = f (x - y)) {c : W → ℝ} (line : ∀ z, f z = c z • z) (flat : Continuous f) (two : ∀ z : W, z ≠ 0 → ∃ y : W, LinearIndependent ℝ ![z, y]) :
    ∃ H : ℝ, ∀ x y, v x - v y = H • (x - y) := by
  have add : ∀ a b, f (a + b) = f a + f b := fun a b => by
    have h1 := same (a + b) b
    have h2 := same (a + b) 0
    have h3 := same b 0
    rw [add_sub_cancel_right] at h1
    rw [sub_zero] at h2 h3
    rw [← h1, ← h2, ← h3]; abel
  let F : W →L[ℝ] W := (AddMonoidHom.mk' f add).toRealLinearMap flat
  have hF : ∀ z, F z = f z := fun z => rfl
  -- independent directions have the same rate
  have pair : ∀ a b, LinearIndependent ℝ ![a, b] → c a = c b := fun a b li => by
    have e := add a b
    rw [line, line a, line b, smul_add] at e
    have z : (c (a + b) - c a) • a + (c (a + b) - c b) • b = 0 := by
      rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at e; rw [← e]; abel
    obtain ⟨p, q⟩ := LinearIndependent.pair_iff.1 li _ _ z
    linarith
  by_cases triv : ∀ z : W, z = 0
  · exact ⟨0, fun x y => by rw [triv (v x - v y), triv (0 • (x - y))]⟩
  push Not at triv
  obtain ⟨e, he⟩ := triv
  obtain ⟨g, eg⟩ := two e he
  refine ⟨c e, fun x y => ?_⟩
  rw [same]
  by_cases z0 : x - y = 0
  · rw [z0, line, smul_zero, smul_zero]
  by_cases li : LinearIndependent ℝ ![e, x - y]
  · rw [line, pair _ _ li]
  · -- on the line of `e` the map is linear
    rw [LinearIndependent.pair_iff' he] at li
    push Not at li
    obtain ⟨t, ht⟩ := li
    rw [← ht, ← hF, map_smul, hF, line e, smul_comm]

/-- **All were at one place**, if they keep their steps. -/
theorem one_place {ι : Type*} {x v : ι → W} {H : ℝ} (hH : H ≠ 0) (law : ∀ i j, v i - v j = H • (x i - x j)) (i j : ι) : x i + (-(1 / H)) • v i = x j + (-(1 / H)) • v j := by
  have : (1 / H) • (v i - v j) = x i - x j := by rw [law, smul_smul, one_div_mul_cancel hH, one_smul]
  rw [smul_sub] at this
  rw [neg_smul, neg_smul, ← sub_eq_zero]
  rw [← sub_eq_zero] at this
  rw [← neg_eq_zero, ← this]; abel

end PMCosmology.OnePlace
