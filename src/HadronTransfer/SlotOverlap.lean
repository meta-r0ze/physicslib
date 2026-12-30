import HadronTransfer.PionSpin

/-!
# How much of two nucleons is in six quarks at one place

Put two nucleons in one common orbit and let each carrier hop by itself, so that alike quarks have the minus sign. What is left of the product?

* `overlap`: **`1/9` in both channels**, spins alike with an odd pn pair, and spin zero with an even one. `forbidden`: nothing for spins alike with an even pn pair.
* This is the part of the product that can be there at all. It is not the chance that two nucleons come so close.
-/

namespace HadronTransfer.SlotOverlap
open PionSpin

/-- A signed list of products of the two normalized nucleon tables,
with their common normalization omitted. -/
abbrev ProductTerms := List (Fin 4 × Fin 4 × ℤ)
def aligned : ProductTerms := [(0,1,1),(1,0,-1)]
def contrary : ProductTerms := [(0,3,1),(2,1,-1),(1,2,1),(3,0,-1)]
def rival : ProductTerms := [(0,1,1),(1,0,1)]

def amplitude (p : ProductTerms) (x y : ℕ) : ℤ :=
  (p.map fun (i,j,k) => k * coeff i x * coeff j y).sum

/-- Contract against the original product after exchanging any subset
of the three same-colour slots. Supplying the sign is the separate-hop
reading. Keeping the original parts instead omits this projection. -/
def contract (p : ProductTerms) (x y : ℕ) : ℤ :=
  let a := x%4
  let b := x/4%4*4
  let c := x/16*16
  let d := y%4
  let e := y/4%4*4
  let f := y/16*16
  amplitude p x y - amplitude p (d+b+c) (a+e+f) -
    amplitude p (a+e+c) (d+b+f) - amplitude p (a+b+f) (d+e+c) +
    amplitude p (d+e+c) (a+b+f) + amplitude p (d+b+f) (a+e+c) +
    amplitude p (a+e+f) (d+b+c) - amplitude p y x

def weight (p : ProductTerms) : ℤ :=
  (p.map fun (i,j,k) => k * ((support i).map fun x => coeff i x *
    ((support j).map fun y => coeff j y * contract p x y).sum).sum).sum

set_option maxHeartbeats 12000000 in
theorem first : weight aligned = 23040 := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem second : weight contrary = 46080 := by decide +kernel
set_option maxHeartbeats 12000000 in
theorem forbidden : weight rival = 0 := by decide +kernel

/-- The antisymmetrizer divides the shuffle sum by the number of
choices of three places from six. The spin-label products here are
orthogonal with squared norm 72 squared apiece. -/
theorem overlap :
    (weight aligned : ℚ) / (Nat.choose 6 3 * 2 * 72^2 : ℚ) = 1/9 ∧
    (weight contrary : ℚ) / (Nat.choose 6 3 * 4 * 72^2 : ℚ) = 1/9 := by
  rw [first,second,show Nat.choose 6 3 = 20 by decide]
  norm_num
end HadronTransfer.SlotOverlap
