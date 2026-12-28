import Offsets

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Bins
open scoped BigOperators Classical

abbrev Letter (p R : ℕ) := Fin (p*R)
abbrev Path (p R : ℕ) := ℕ → Letter p R

variable {p R : ℕ} [NeZero p] [NeZero R]

def fresh (d : Path p R) (n : ℕ) (x : Letter p R) :=
  x ≠ 0 ∧ ∀ j < n, d j ≠ x

def legal (d : Path p R) (n : ℕ) := ∀ j < n, fresh d j (d j)

def used (d : Path p R) (n : ℕ) (c : Fin R) :=
  ∑ j ∈ range n, if offset p R (d j) = c then 1 else (0 : ℕ)

def mass (d : Path p R) (n : ℕ) : ℝ :=
  if legal d n then ∏ c, weight p (available p R c) (used d n c) else 0

def factor (p m k : ℕ) : ℝ :=
  if k < p/2 then (p:ℝ) / ((m-k : ℕ) : ℝ) else 0

/-- Density relative to a uniform choice from the p letters of this bin. -/
def odds (d : Path p R) (n : ℕ) (x : Letter p R) : ℝ :=
  let c := offset p R x
  if fresh d n x then factor p (available p R c) (used d n c) else 0

variable {d e : Path p R} {n : ℕ}

theorem legal_succ : legal d (n+1) ↔ legal d n ∧ fresh d n (d n) := by
  refine ⟨fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩, ?_⟩
  rintro ⟨h, h'⟩ j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hi | rfl
  · exact h j hi
  · exact h'

theorem legal_eq (h : ∀ j < n, d j = e j) : legal d n ↔ legal e n := by
  unfold legal fresh
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [h j hj]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [h i (hi.trans hj)]

omit [NeZero p] in
theorem used_eq (h : ∀ j < n, d j = e j) (c : Fin R) : used d n c = used e n c := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem mass_eq (h : ∀ j < n, d j = e j) : mass d n = mass e n := by
  simp only [mass, legal_eq h, used_eq h]

theorem factor_eq (p m k : ℕ) :
    weight p m (k+1) = weight p m k * factor p m k := by
  by_cases hk : k < p/2
  · simp only [weight, factor, ite_eq_left hk, ite_eq_left hk.le,
      ite_eq_left (show k+1 ≤ p/2 by omega), Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
    rw [div_mul_div_comm, mul_comm (↑(m-k) : ℝ)]
  · simp [weight, factor, hk, show ¬ k+1 ≤ p/2 by omega]

omit [NeZero p] in
theorem bump (d : Path p R) (n : ℕ) :
    (∏ c, weight p (available p R c) (used d (n+1) c)) =
    (∏ c, weight p (available p R c) (used d n c)) *
      factor p (available p R (offset p R (d n))) (used d n (offset p R (d n))) := by
  let f (c : Fin R) := factor p (available p R c) (used d n c)
  have h (c : Fin R) : weight p (available p R c) (used d (n+1) c) =
      weight p (available p R c) (used d n c) * (if offset p R (d n) = c then f c else 1) := by
    unfold used
    rw [sum_range_succ]
    split
    · exact factor_eq _ _ _
    · simp
  simp_rw [h]
  rw [prod_mul_distrib, prod_ite_eq, ite_eq_left (mem_univ _)]

theorem next_mass (d : Path p R) (n : ℕ) :
    mass d (n+1) = mass d n * odds d n (d n) := by
  by_cases h : legal d n <;> by_cases h' : fresh d n (d n) <;>
    simp [mass, legal_succ, h, h', odds, bump]

end Lumen.Law
end
