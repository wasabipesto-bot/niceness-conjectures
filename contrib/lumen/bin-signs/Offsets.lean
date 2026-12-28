import Transfer

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

def offset (p R : ℕ) [NeZero R] (d : Fin (p*R)) : Fin R :=
  ⟨d.val % R, Nat.mod_lt _ (NeZero.pos R)⟩

def available (p R : ℕ) [NeZero R] (c : Fin R) := if c = 0 then p-1 else p

/-- The two letters at each position, square first, starting at the units. -/
def digits (b n : ℕ) [NeZero b] (u v : ℕ) (j : Fin (2*n)) : Fin b :=
  ⟨((if j.val%2 = 0 then u else v) / b^(j.val/2)) % b, Nat.mod_lt _ (NeZero.pos b)⟩

variable {p R r m : ℕ} [NeZero p] [NeZero R]

def paired (p R : ℕ) [NeZero p] [NeZero R] (U : Finset (Fin (p*R)))
    (a : Fin (2*r) → Fin (p*R)) (b : Fin (2*m) → Fin (p*R)) :=
  score p (available p R) (offset p R) (insert 0 U) a b

variable {X Y S J : Type} [Fintype S] [Fintype J]

theorem fixedSet (U : Finset (Fin (p*R))) (lo : X → Fin (2*r) → Fin (p*R))
    (hi : Y → Fin (2*m) → Fin (p*R)) (x : S → X) (y : S → Y) (z : S → J → Y)
    {E : ℕ} {ε : ℝ} (ht : Tests x y z E ε) :
    ‖𝔼 s, ((paired p R U (lo (x s)) (hi (y s)) : ℂ) -
      𝔼 j, (paired p R U (lo (x s)) (hi (z s j)) : ℂ))‖^E ≤ (100^(r+m))^E * ε := by
  have ha (c : Fin R) : p-1 ≤ available p R c := by unfold available; split <;> omega
  have h := weighted (NeZero.pos p) (available p R) ha (offset p R) (insert 0 U) lo hi x y z ht
  rw [← mul_add, pow_mul, show (10:ℝ)^2 = 100 by norm_num] at h
  exact h

end Lumen.Bins
end
