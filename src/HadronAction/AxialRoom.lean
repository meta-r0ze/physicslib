import HadronAction.ExchangePhase

/-!
# How far below `5/3` is the axial count, if place and spin go together?

`HadronSubstrate.AxialCount` has `5/3` for three quarks in one common wave. Let the wave of the places be another one for each arrangement of spin and of u and d. At one configuration of the places the state is a block `a, b, c, d`.

* `deficit`: the count is `5/3` less a sum of squares, exactly.
* `saturated`: it is `5/3` only if the block is one number. So a common wave keeps `5/3`, and a price for spins alike at one place lowers it (`HadronAction.ReturnRate`, table).

This is the reading that keeps the axis. No current of a moving quark is derived here.
-/

namespace HadronAction.AxialRoom

/-- The diagonal axial reading of a real spin by flavour block
[[a,b],[c,d]] with the same [[x,y],[y,z]] on both indices. -/
def read (a b c d x y z : ℝ) :=
  a*(x*x*a+x*y*(b+c)+y*y*d) + b*(x*y*a+x*z*b+y*y*c+y*z*d) +
  c*(x*y*a+y*y*b+x*z*c+y*z*d) + d*(y*y*a+y*z*(b+c)+z*z*d)

/-- In the two sum-zero bases (1,-1,0) and (1,1,-2), normalised,
the first two slots have opposite off-diagonal entries. -/
theorem deficit (a b c d u : ℝ) (hu : u^2 = 1/3) :
    5/3*(a^2+b^2+c^2+d^2) -
    (read a b c d 0 u (2/3) + read a b c d 0 (-u) (2/3) +
     read a b c d 1 0 (-1/3)) =
    2/3*(a-d)^2 + 2/3*(b+c)^2 + 4/3*(b-c)^2 := by
  unfold read
  linear_combination (-4*(a*d+b*c))*hu

theorem saturated (a b c d : ℝ) :
    2/3*(a-d)^2 + 2/3*(b+c)^2 + 4/3*(b-c)^2 = 0 ↔
    a = d ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have p : (a-d)^2 = 0 := by nlinarith [sq_nonneg (b+c),sq_nonneg (b-c)]
    have q : (b+c)^2 = 0 := by nlinarith [sq_nonneg (b-c)]
    have r : (b-c)^2 = 0 := by linarith
    simp only [sq_eq_zero_iff] at p q r
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring

end HadronAction.AxialRoom
