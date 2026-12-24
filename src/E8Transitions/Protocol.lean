import Mathlib.Data.Pi.Interval
import E8Substrate.Lattices
import Mathlib.Tactic

/-!
# Local agreement under insertion

Use the simple-root coordinates of `Lattices.d4Roots`. A frame records
how root directions are read at a site. Several frames may project to one
site. The Lean obstruction assumes composable translation of frames and
reachability of every site from every frame. It does not assume injectivity
of the developed chart. Only the four simple links need be unchanged in
the exterior.

`no_bounded_addition` uses connectedness of the exterior and a finite
pigeonhole argument. `one_on_ray` shows the sharp distinction between
the number of new sites and the support of the edit.

## From unlabelled links to the frame hypotheses (geometric argument)

Here full link means the induced graph on the neighbours, as in the
D₄ root graph. A frame identifies this graph with the roots, adjacent
when their inner product is one. This reduction is given in prose.
The Lean proof starts at the frame conditions of `local_obstruction`.

For an edge in direction r = e₁+e₂ the common neighbours have labels
eᵢ ± eⱼ with i in {1,2} and j in {3,4}. They form a cube centred at r/2,
with orthogonal half-edge vectors (e₁−e₂)/2, (e₃+e₄)/2, (e₃−e₄)/2.
Every cube symmetry permutes and signs those vectors. It extends to
the link fixing r: the other roots are −r, the opposite cube, and
the six doubled signed half-edge vectors. The extension is unique
even as a graph map. The six perpendicular roots touch distinct cube
faces, the opposite cube vertices each touch one distinct cube vertex,
and −r touches none. Signed permutations take r to any root.

Transport a frame across the edge by prescribing the reverse direction
and subtracting r from the eight common labels. This matches the two
cubes and hence fixes a unique frame. Reversing undoes it. Around a
triangle the returned frame fixes the two outgoing triangle directions
and the labels of every common neighbour of the triangle. In the cube
at one outgoing direction this fixes the other vertex and its three
cube neighbours, hence the entire cube and frame. This gives tri.
All roots are reached by simple steps and their reverses: the positive
roots are the three leaves, the centre plus any subset of leaves,
and twice the centre plus all leaves. Each successive sum is a root.
Thus graph connectivity gives the reachability used below. Enlarge the
edit box by a collar to keep exterior frames and their overlaps intact.
-/

namespace E8Transitions.Protocol
open E8Substrate.Lattices

/-- Integer simple-root coordinates. -/
abbrev Site := Fin 4 → ℤ

theorem simple_links (i : Fin 4) : d4Norm (Pi.single i 1) = 2 := by
  fin_cases i <;> norm_num [d4Norm, Pi.single_apply]

/-- In D₄, two different leaves of the Dynkin diagram both join the
central root. The three-root sum is again a root. Thus matching transports
around nearest-neighbour triangles already gives commuting primitive steps. -/
theorem triangle_commute {F : Type*} (step : Site → Equiv.Perm F)
    (tri : ∀ x y, d4Norm x = 2 → d4Norm y = 2 → d4Norm (x+y) = 2 →
      step (x+y) = step x * step y) (i j : Fin 4) :
    Commute (step (Pi.single i 1)) (step (Pi.single j 1)) := by
  let a (k : Fin 4) : Site := Pi.single k 1
  have swap (x y : Site) (hx : d4Norm x = 2) (hy : d4Norm y = 2)
      (hxy : d4Norm (x+y) = 2) : step x * step y = step y * step x := by
    rw [← tri x y hx hy hxy, ← tri y x hy hx (by rwa [add_comm]), add_comm]
  have arm : ∀ k : Fin 4, k ≠ 1 → d4Norm (a k + a 1) = 2 := by
    unfold a
    decide +kernel
  have path : ∀ k l : Fin 4, k ≠ l → k ≠ 1 → l ≠ 1 →
      d4Norm (a k + a 1 + a l) = 2 := by
    unfold a
    decide +kernel
  by_cases eq : i = j
  · subst j; exact Commute.refl _
  by_cases hi : i = 1
  · subst i; exact (swap _ _ (simple_links j) (simple_links 1) (arm j (Ne.symm eq))).symm
  by_cases hj : j = 1
  · subst j; exact swap _ _ (simple_links i) (simple_links 1) (arm i hi)
  have e := swap _ _ (arm i hi) (simple_links j) (path i j eq hi hj)
  rw [tri _ _ (simple_links i) (simple_links 1) (arm i hi),
    mul_assoc, ← swap _ _ (simple_links j) (simple_links 1) (arm j hj),
    ← mul_assoc, ← mul_assoc] at e
  exact mul_right_cancel e

/-- Moving one coordinate at a time while another stays outside the box
connects any exterior point to the same corner. -/
private theorem exterior {R : ℕ} (P : Site → Prop)
    (edge : ∀ (x : Site) (i j : Fin 4), i ≠ j → (R : ℤ) < |x j| →
      (P x ↔ P (x + Pi.single i 1)))
    (corner : P (fun _ => (R : ℤ) + 1))
    (x : Site) (j : Fin 4) (far : (R : ℤ) < |x j|) : P x := by
  have line (y : Site) (i k : Fin 4) (ne : i ≠ k) (h : (R : ℤ) < |y k|) (z : ℤ) :
      P y ↔ P (Function.update y i z) := by
    have next (t : ℤ) : P (Function.update y i t) ↔ P (Function.update y i (t+1)) := by
      rw [edge _ i k ne (by simpa [ne.symm] using h)]
      apply iff_of_eq; apply congrArg P
      funext l
      by_cases e : l = i
      · subst l; simp
      · simp [e]
    have all (t : ℤ) : P (Function.update y i 0) ↔ P (Function.update y i t) := by
      induction t using Int.induction_on with
      | zero => rfl
      | succ n ih => exact ih.trans (next _)
      | pred n ih => exact ih.trans (by simpa using (next (-(n:ℤ)-1)).symm)
    simpa using (all (y i)).symm.trans (all z)
  let c := (R : ℤ) + 1
  have row (y : Site) (k : Fin 4) (h : (R : ℤ) < |y k|) :
      P y ↔ P (Function.update (fun _ => c) k (y k)) := by
    have sweep (s : Finset (Fin 4)) (avoid : k ∉ s) :
        P y ↔ P (fun i => if i ∈ s then c else y i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.mem_insert, not_or] at avoid
        refine (ih avoid.2).trans ?_
        rw [line _ i k (Ne.symm avoid.1) (by simpa [avoid.2] using h) c]
        apply iff_of_eq; apply congrArg P
        funext l
        by_cases e : l = i
        · subst l; simp
        · simp [e]
    convert sweep (Finset.univ.erase k) (by simp) using 2
    funext i
    by_cases e : i = k
    · subst i; simp
    · simp [e]
  rw [row x j far]
  obtain ⟨i, hi⟩ := exists_ne j
  rw [line _ j i hi.symm (by simp [hi, c, abs_of_pos (show (0 : ℤ) < R+1 by omega)]) c]
  simpa [c] using corner

/-- A connected lattice with consistent transport of root frames has
no room for extra vertices inside a bounded edit. The orbit may have
holonomy: only surjectivity on sites is used. -/
theorem no_bounded_addition {F V : Type*} [AddAction Site F]
    (site : F → V) (connected : ∀ f : F, Function.Surjective (fun x : Site => site (x +ᵥ f)))
    (old : Site → F) (keep : Function.Injective (site ∘ old)) (R : ℕ)
    (outside : ∀ (x : Site) (i j : Fin 4), i ≠ j → (R : ℤ) < |x j| →
      old (x + Pi.single i 1) = (Pi.single i 1 : Site) +ᵥ old x) :
    Function.Surjective (site ∘ old) := by
  classical
  let c : Site := fun _ => (R : ℤ) + 1
  let f := (-c) +ᵥ old c
  let chart (x : Site) := site (x +ᵥ f)
  have same (x : Site) (j : Fin 4) (far : (R : ℤ) < |x j|) :
      chart x = (site ∘ old) x := by
    apply congrArg site
    apply exterior (R := R) (fun y => y +ᵥ f = old y) _ _ x j far
    · intro y i k ne h
      rw [outside y i k ne h, add_comm y, add_vadd]
      exact ⟨congrArg _, fun e => by
        have := congrArg (fun u => (-(Pi.single i 1 : Site)) +ᵥ u) e
        simpa using this⟩
    · change c +ᵥ ((-c) +ᵥ old c) = _
      simp [c]
  let box := Finset.Icc (fun _ : Fin 4 => -(R : ℤ)) (fun _ => (R : ℤ))
  have off (x : Site) (hx : x ∉ box) : chart x = (site ∘ old) x := by
    by_contra ne
    have b (j : Fin 4) : |x j| ≤ (R : ℤ) := le_of_not_gt fun h => ne (same x j h)
    exact hx (Finset.mem_Icc.mpr ⟨fun j => (abs_le.mp (b j)).1, fun j => (abs_le.mp (b j)).2⟩)
  have eq : box.image (site ∘ old) = box.image chart := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy⟩ := connected f ((site ∘ old) x)
      refine Finset.mem_image.mpr ⟨y, ?_, hy⟩
      by_contra out
      exact out ((keep ((off y out).symm.trans hy)).symm ▸ hx)
    · rw [Finset.card_image_of_injective _ keep]
      exact Finset.card_image_le
  intro v
  obtain ⟨x,hx⟩ := connected f v
  by_cases h : x ∈ box
  · have hv : v ∈ box.image chart := Finset.mem_image.mpr ⟨x,h,hx⟩
    rw [← eq] at hv
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hv
    exact ⟨y,hy⟩
  · exact ⟨x,(off x h).symm.trans hx⟩

/-- Local version. Frames move reversibly along each root. Agreement on
triangles suffices, and reachability only asks that the component reached
by primitive moves in both directions projects onto the lattice. -/
theorem local_obstruction {F V : Type*} (site : F → V) (step : Site → Equiv.Perm F)
    (tri : ∀ x y, d4Norm x = 2 → d4Norm y = 2 → d4Norm (x+y) = 2 →
      step (x+y) = step x * step y)
    (connected : ∀ (f : F) (P : F → Prop), P f →
      (∀ u i, P u ↔ P (step (Pi.single i 1) u)) → ∀ v, ∃ u, P u ∧ site u = v)
    (old : Site → F) (keep : Function.Injective (site ∘ old)) (R : ℕ)
    (outside : ∀ (x : Site) (i j : Fin 4), i ≠ j → (R : ℤ) < |x j| →
      old (x + Pi.single i 1) = step (Pi.single i 1) (old x)) :
    Function.Surjective (site ∘ old) := by
  let p (i : Fin 4) := step (Pi.single i 1)
  let move (x : Site) := (p 0 ^ x 0 * p 1 ^ x 1) * (p 2 ^ x 2 * p 3 ^ x 3)
  have compose (x y : Site) : move (x + y) = move x * move y := by
    have comm (i j : Fin 4) : Commute (p i ^ y i) (p j ^ x j) :=
      (triangle_commute step tri i j).zpow_zpow _ _
    have cross := ((comm 0 2).mul_right (comm 0 3)).mul_left
      ((comm 1 2).mul_right (comm 1 3))
    simp only [move, Pi.add_apply, zpow_add]
    rw [(comm 0 1).mul_mul_mul_comm, (comm 2 3).mul_mul_mul_comm, cross.mul_mul_mul_comm]
  have basis (i : Fin 4) : move (Pi.single i 1) = step (Pi.single i 1) := by
    fin_cases i <;> simp [move, p]
  let _ : AddAction Site F := {
    vadd := fun x f => move x f
    zero_vadd := by intro f; change move 0 f = f; simp [move]
    add_vadd := by intro x y f; change move (x+y) f = move x (move y f); rw [compose]; rfl }
  apply no_bounded_addition site _ old keep R
  · intro x i j ne far
    change _ = move (Pi.single i 1) (old x)
    rw [basis, outside x i j ne far]
  · intro f v
    have stable (u : F) (i : Fin 4) :
        u ∈ Set.range (fun x => move x f) ↔ step (Pi.single i 1) u ∈ Set.range (fun x => move x f) := by
      rw [← basis]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨Pi.single i 1 + x, by dsimp only; rw [compose]; rfl⟩
      · rintro ⟨x,hx⟩
        refine ⟨x - Pi.single i 1, (move (Pi.single i 1)).injective ?_⟩
        rw [← hx, ← Equiv.Perm.mul_apply, ← compose, add_sub_cancel]
    obtain ⟨_, ⟨x,rfl⟩, hx⟩ := connected f _ ⟨0,by simp [move]⟩ stable v
    exact ⟨x, hx⟩

/-- Unbounded support changes the minimum. Place the new vertex at zero
and move each old vertex on a simple-root ray by one root. Pulling the
root links back along this bijection preserves the full induced link.
All off-ray vertices retain their addresses. -/
theorem one_on_ray :
    let ray := fun n : ℕ => (Pi.single 0 (n : ℤ) : Site)
    ∃ place : Option Site ≃ Site, place none = 0 ∧
      (∀ n, place (some (ray n)) = ray (n+1)) ∧
      ∀ x ∉ Set.range ray, place (some x) = x := by
  classical
  intro ray
  have inj : Function.Injective ray := by
    intro n m e
    simpa [ray] using congrFun e 0
  let p : Option Site → Site
    | none => ray 0
    | some x => if h : ∃ n, ray n = x then ray (h.choose + 1) else x
  have onRay (n : ℕ) : p (some (ray n)) = ray (n+1) := by
    have h : ∃ m, ray m = ray n := ⟨n,rfl⟩
    simp only [p, dite_eq_left h, inj h.choose_spec]
  have off (x : Site) (h : x ∉ Set.range ray) : p (some x) = x := dite_eq_right h
  have casesP (Q : Option Site → Prop) (base : Q none)
      (on : ∀ n, Q (some (ray n))) (other : ∀ x ∉ Set.range ray, Q (some x)) :
      ∀ u, Q u := by
    rintro (_|x)
    · exact base
    by_cases h : x ∈ Set.range ray
    · obtain ⟨n,rfl⟩ := h
      exact on n
    · exact other x h
  have pinj : Function.Injective p := by
    intro x y
    induction x using casesP <;> induction y using casesP <;>
      intro eq <;> try rfl
    all_goals
      simp (disch := assumption) only [onRay, off, show p none = ray 0 from rfl] at eq
    all_goals first
      | exact (Nat.zero_ne_add_one _ (inj eq)).elim
      | exact (Nat.zero_ne_add_one _ (inj eq.symm)).elim
      | exact congrArg some (congrArg ray (Nat.succ.inj (inj eq)))
      | exact congrArg some eq
      | exact False.elim (by apply_assumption; exact ⟨_, eq⟩)
      | exact False.elim (by apply_assumption; exact ⟨_, eq.symm⟩)
  have onto : Function.Surjective p := by
    intro x
    by_cases h : x ∈ Set.range ray
    · obtain ⟨n,rfl⟩ := h
      cases n with
      | zero => exact ⟨none,rfl⟩
      | succ n => exact ⟨some (ray n), onRay n⟩
    · exact ⟨some x,off x h⟩
  exact ⟨Equiv.ofBijective p ⟨pinj,onto⟩, by change ray 0 = 0; simp [ray], onRay, off⟩

end E8Transitions.Protocol
