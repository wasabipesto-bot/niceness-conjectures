import Mixture
import Offsets

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators
open scoped Classical

variable {X Y S J I D : Type} [Fintype S] [Fintype J]
variable {p R r m n k : ℕ} [NeZero p] [NeZero R]

/-- A tuple imposes separate restrictions on the two sides of the cut. -/
def event (L : I → X → Prop) (H : I → Y → Prop) (i : I) (x : X) (y : Y) : ℝ :=
  if L i x ∧ H i y then 1 else 0

theorem gate (L : I → X → Prop) (H : I → Y → Prop) (i : I) : Sep (event L H i) := by
  convert Sep.atom (fun x => if L i x then (1:ℝ) else 0)
    (fun y => if H i y then (1:ℝ) else 0)
    (fun _ => by split <;> simp) (fun _ => by split <;> simp) using 1
  funext x y
  unfold event
  split_ifs <;> simp_all

/-- Digit positions are zero-based. A deadline j applies through the first j pairs.
    d is the number of pairs before this part of the word. -/
def respects [Zero D] (tuple : I → Fin k → D) (due : I → Fin k → ℕ)
    (d : ℕ) (i : I) (v : Fin (2*n) → D) : Prop :=
  ∀ q, tuple i q ≠ 0 ∧ ∀ j, d + j.val/2 < due i q → v j ≠ tuple i q

def tilt (U : Finset (Fin (p*R))) (s : Finset I) (w : I → ℝ)
    (L : I → (Fin (2*r) → Fin (p*R)) → Prop)
    (H : I → (Fin (2*m) → Fin (p*R)) → Prop) (t u : ℝ)
    (a : Fin (2*r) → Fin (p*R)) (b : Fin (2*m) → Fin (p*R)) :=
  paired p R U a b * Real.exp (t * (stat s w (event L H) a b - u))

theorem exponential (U : Finset (Fin (p*R))) (s : Finset I) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1)
    (L : I → (Fin (2*r) → Fin (p*R)) → Prop)
    (H : I → (Fin (2*m) → Fin (p*R)) → Prop)
    (t u : ℝ) (hu : |u| ≤ 1)
    (lo : X → Fin (2*r) → Fin (p*R)) (hi : Y → Fin (2*m) → Fin (p*R))
    (x : S → X) (y : S → Y) (z : S → J → Y)
    {E : ℕ} {ε : ℝ} (ht : Tests x y z E ε) :
    ‖𝔼 a, ((tilt U s w L H t u (lo (x a)) (hi (y a)) : ℂ) -
      𝔼 j, (tilt U s w L H t u (lo (x a)) (hi (z a j)) : ℂ))‖^E ≤
        (100^(r+m) * Real.exp (2*|t|))^E * ε := by
  have ht' (g : X → ℝ) (f : Y → ℝ) (hg : ∀ a, |g a| ≤ 1) (hf : ∀ b, |f b| ≤ 1) :
      ‖difference x y z (fun a b => g a * f b)‖^E ≤ ε := by
    have hh := ht (fun a => g a) (fun b => f b) (by simpa using hg) (by simpa using hf)
    change ‖𝔼 a, (((g (x a) * f (y a) : ℝ) : ℂ) -
      𝔼 j, ((g (x a) * f (z a j) : ℝ) : ℂ))‖^E ≤ ε
    simp only [Complex.ofReal_mul, ← mul_expect, ← mul_sub]
    exact hh
  have ha (c : Fin R) : p-1 ≤ available p R c := by unfold available; split <;> omega
  have hp := (separate (NeZero.pos p) (available p R) ha (offset p R) (insert 0 U)).pull lo hi
  rw [← mul_add, pow_mul, show (10:ℝ)^2 = 100 by norm_num] at hp
  exact centered (P := fun a b => paired p R U (lo a) (hi b)) (difference x y z) ht'
    s w hw hs (fun i a b => event L H i (lo a) (hi b))
    (fun i => (gate L H i).pull lo hi)
    (fun i a b => by unfold event; split <;> simp) t u hu (by positivity) hp

end Lumen.Bins
end
