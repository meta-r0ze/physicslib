import E8Action.Link.LinkWorld

/-!
# Colour on the links, with three values: hop, link and triangle in one pulse

`LinkWorld` has whole numbers on the links, for electric charge. Colour that is not neutral has a rest in `ℤ/3`, the centre of `SU(3)`. This module has the same total for that rest on one triangle of silent links.

* `hop`, `round`: a hop that writes its link keeps the law of Gauss, and so does a turn of the triangle. `required`: a hop with no write breaks it.
* `total`: the price `t` of a hop, `s` of a link that is not neutral, and `b` of the triangle. `keeps`, `reversible`: the whole pulse keeps the law and loses nothing, at all strengths.
* `one_link`: one hop from a neutral place costs `s` more.

**Limits.** Three quarks at a place and none look alike here. The wave of a colour on many links needs all of `SU(3)` (`ColourPrice`). The three strengths are put in.
-/

noncomputable section
namespace E8Action.CentrePulse
open Matrix OnePulse
abbrev Z := ZMod 3
/-- Three sites and the oriented edges i → i+1 on one triangle.
The first component is triality, the second outgoing link flux. -/
abbrev Config := (Z → Z) × (Z → Z)

def law (s : Config) (i : Z) : Z := s.1 i - (s.2 i - s.2 (i-1))

def write (a : Z) (s : Config) : Config :=
  (fun i => s.1 i - (if i = a then 1 else 0) + (if i = a+1 then 1 else 0),
   fun i => s.2 i - (if i = a then 1 else 0))

def around (s : Config) : Config := (s.1, fun i => s.2 i + 1)

theorem hop (a : Z) (s : Config) (i : Z) : law (write a s) i = law s i := by
  simp only [law,write,sub_eq_iff_eq_add]
  split_ifs <;> abel

theorem required (a : Z) (s : Config) :
    law ((write a s).1,s.2) a ≠ law s a := by
  simp [law,write]

theorem round (s : Config) (i : Z) : law (around s) i = law s i := by
  simp [law,around]

/-- Supplied equal hop entries and a triangle plus its reverse.
A different coefficient of either preserves the same law. -/
def forward (t b : ℝ) (x y : Config) : ℝ :=
  (∑ a : Z, if x = write a y then -t else 0) +
    (if x = around y then -b/2 else 0)

/-- Supplied price s per nonzero centre flux. The constant b makes
the triangle term b times one minus the real part of the round. -/
def total (t s b : ℝ) : Matrix Config Config ℂ := of fun x y =>
  ((if x = y then b + ∑ a : Z, (if x.2 a = 0 then 0 else s) else 0 : ℝ) : ℂ)
    + (forward t b x y + forward t b y x : ℝ)

theorem hermitian (t s b : ℝ) : (total t s b)ᴴ = total t s b := by
  ext x y
  by_cases h : x = y
  · subst y; simp [total]
  · simp [total,h,Ne.symm h,add_comm]

theorem keeps (t s b : ℝ) (n : ℕ) {x y : Config}
    (go : (pulse (total t s b) ^ n) x y ≠ 0) (i : Z) : law x i = law y i := by
  let g : Config → ℂ := fun u => ((law u i).val : ℂ)
  have zero (u v : Config) (ne : law u i ≠ law v i) : forward t b u v = 0 := by
    have h (a : Z) : u ≠ write a v := fun e => ne (by rw [e, hop])
    have r : u ≠ around v := fun e => ne (by rw [e, round])
    simp [forward,h,r]
  have c : Commute (diagonal g) (total t s b) := by
    apply LinkWorld.reads_same
    intro u v nz
    by_cases h : law u i = law v i
    · simp [g,h]
    have ne : u ≠ v := fun e => h (by rw [e])
    exact (nz (by simp [total,ne,zero u v h,zero v u (Ne.symm h)])).elim
  have d : Commute (diagonal g) (pulse (total t s b) ^ n) :=
    (Commute.exp_right (c.smul_right (-Complex.I))).pow_right n
  have e := congrFun (congrFun d.eq x) y
  rw [diagonal_mul, mul_diagonal, mul_comm] at e
  have l := mul_left_cancel₀ go e
  apply ZMod.val_injective
  exact_mod_cast (show ((law x i).val : ℂ) = (law y i).val from l)

theorem reversible (t s b : ℝ) :
    (pulse (total t s b))ᴴ * pulse (total t s b) = 1 :=
  pulse_unitary (hermitian t s b)

set_option synthInstance.maxSize 4096 in
/-- Triality zero can represent three quarks at one vertex.
Transferring one unit costs s on the diagonal relative to that state. -/
theorem one_link (t s b : ℝ) :
    let x : Config := (0,0)
    let y := write 0 x
    total t s b y x = -(t : ℂ) ∧
    total t s b y y - total t s b x x = s ∧
    total t s b (around x) x = -(b : ℂ)/2 := by
  let x : Config := (0,0)
  let y := write 0 x
  let z := around x
  have a : y ≠ x ∧ z ≠ x ∧ x ≠ around x ∧ y ≠ around y ∧ y ≠ around x ∧
      x ≠ around y ∧ x ≠ around z ∧
      (∀ i, y = write i x ↔ i = 0) ∧
      ∀ i, x ≠ write i y ∧ x ≠ write i x ∧ y ≠ write i y ∧
        z ≠ write i x ∧ x ≠ write i z := by
    unfold y z x
    decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := a
  have e : ∑ i : Z, (if y.2 i = 0 then (0 : ℝ) else s) = s := by
    simp [y,write,x]
  change total t s b y x = _ ∧ total t s b y y - total t s b x x = _ ∧
    total t s b z x = _
  have g (i : Z) := (h₉ i).1
  have l (i : Z) := (h₉ i).2.1
  have m (i : Z) := (h₉ i).2.2.1
  have n (i : Z) := (h₉ i).2.2.2.1
  have o (i : Z) := (h₉ i).2.2.2.2
  have f (i : Z) : x.2 i = 0 := rfl
  simp [total, forward,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,g,l,m,n,o,e,f]
  simp [apply_ite Complex.ofReal, z]

end E8Action.CentrePulse
