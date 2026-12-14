/- A second, executable check of the proposed C6 witnesses. Lean 4.36.0.
   Uses ordinary natural numbers. This is a computation, not a kernel proof. -/

structure Cert where
  k : Nat
  m : Nat
  s : Nat
  head : Nat
  first : Nat
  start : Nat
  delta : Nat
  modulus : Nat
  last : Nat
  expected : Nat

def certs : List Cert := [
  ⟨18,126,396,1782,20878918117,21860454252,22443897231,22906317483,1589445764,197699⟩,
  ⟨21,86,4820,18,3467995752563,884997022921,486947976445,4398042316801,50955817537,1622548⟩,
  ⟨22,168,4904,9410,591019352364,1905578108520,5850905884395,5864059218603,4444741919241,3285910⟩,
  ⟨23,235,6835,588,62659206565529,37468663874215,54679758997952,70368727400449,39067297021047,6656976⟩,
  ⟨25,310,20950,32,395437125706551,1038077503117858,875341588590803,1125899839733761,300155747196908,27131324⟩,
  ⟨26,138,95145,49667,35860159681736,241817504427739,1501057828696815,1501199831050923,11784940825355,52777706⟩]

/-- Concatenate blocks i, ..., i + size - 1 from left to right. -/
def blocks (c : Cert) (ones i size : Nat) : Nat :=
  if size ≤ 1 then
    ones + if i = c.s then c.last else (c.start + (i-1)*c.delta) % c.modulus
  else
    let t := size / 2
    ((blocks c ones i (size-t)) <<< (c.k*c.m*t)) + blocks c ones (i+size-t) t
termination_by size
decreasing_by all_goals omega

def root (c : Cert) : Nat :=
  let b := 2^c.k
  let p := b-1
  let L := (b+3)/5
  let ones := (b^c.m-1)/p
  (c.head*p*p <<< (c.k*(L-3))) + (c.first <<< (c.k*c.s*c.m)) + blocks c ones 1 c.s

/-- Mark all digits including internal zeros. Only the top call determines the width. -/
def mark (k x width : Nat) (a : ByteArray) : ByteArray :=
  if width ≤ 1 then a.set! x 1
  else
    let right := width / 2
    let shift := k*right
    let low := x &&& ((1 <<< shift) - 1)
    let acc := mark k low right a
    mark k (x >>> shift) (width - right) acc
termination_by width
decreasing_by all_goals omega

def check (c : Cert) : IO Unit := do
  let n := root c
  let b := 2^c.k
  let sq := n^2
  let cu := n^3
  let ls := sq.log2 / c.k + 1
  let lc := cu.log2 / c.k + 1
  let a := mark c.k sq ls (ByteArray.mk (Array.replicate b 0))
  let used := mark c.k cu lc a
  let mut d := 0
  for i in [:b] do
    if used[i]! == 1 then d := d+1
  IO.println s!"{c.k} {n % 1000000007} {n % 1000000009} {ls} {lc} {d}"
  if n == 0 || n.log2 / c.k ≥ (b-2)/5+1 || ls+lc != b || d != c.expected || 4*d < 3*b then
    throw <| IO.userError s!"failed k={c.k}"

def main : IO Unit := certs.forM check
