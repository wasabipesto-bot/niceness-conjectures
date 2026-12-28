import Rows

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

/-- m is the number of available letters in the bin, before reading any words. -/
def weight (p m k : ℕ) : ℝ :=
  if k ≤ p/2 then (p : ℝ)^k / (m.descFactorial k : ℝ) else 0

theorem falling {p m k : ℕ} (hp : 0 < p) (hm : p-1 ≤ m) (hk : k ≤ p/2) :
    0 < m.descFactorial k ∧ p^k ≤ 2^k * m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [Nat.descFactorial_succ, pow_succ, pow_succ]
    refine ⟨Nat.mul_pos (by omega) h₁, ?_⟩
    calc
      _ ≤ (2^k * m.descFactorial k) * (2 * (m-k)) :=
        Nat.mul_le_mul h₂ (by omega)
      _ = _ := by ring

theorem decay {p m : ℕ} (hp : 0 < p) (hm : p-1 ≤ m) :
    Decay (fun k => weight p m k / 5^k) := by
  constructor
  · simp [weight]
  · intro k
    unfold weight
    split <;> positivity
  · intro k
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold weight
    split
    next hk =>
      obtain ⟨hd, h⟩ := falling hp hm hk
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast h
    next => positivity

variable {C D : Type} [DecidableEq C] [Fintype C] {n m : ℕ}

def count (bin : D → C) (x : Fin n → D) (c : C) :=
  #{j | bin (x j) = c}

theorem total (bin : D → C) (x : Fin n → D) : ∑ c, count bin x c = n := by
  simpa [count] using sum_card_fiberwise_eq_card_filter
    (univ : Finset (Fin n)) univ (fun j => bin (x j))

theorem total_two (bin : D → C) (x : Fin n → D) (y : Fin m → D) :
    ∑ c, (count bin x c + count bin y c) = n+m := by
  rw [sum_add_distrib, total, total]

omit [Fintype C] in
theorem size (bin : D → C) (x : Fin n → D) (c : C) : count bin x c ≤ n := by
  simpa [count] using card_filter_le (univ : Finset (Fin n)) (fun j => bin (x j) = c)

def weights (p : ℕ) (avail : C → ℕ) (bin : D → C) (x : Fin n → D) (y : Fin m → D) :=
  ∏ c, weight p (avail c) (count bin x c + count bin y c)

theorem bins {p : ℕ} (hp : 0 < p) (avail : C → ℕ) (ha : ∀ c, p-1 ≤ avail c)
    (bin : D → C) : Sep (fun (x : Fin n → D) (y : Fin m → D) =>
      weights p avail bin x y / 5^(n+m)) := by
  have h := product univ (fun c (x : Fin n → D) (y : Fin m → D) =>
      weight p (avail c) (count bin x c + count bin y c) / 5^(count bin x c + count bin y c))
    (fun c => joint (decay hp (ha c)) (fun x => count bin x c) (fun y => count bin y c)
      n (fun x => size bin x c))
  convert h using 1
  funext x y
  rw [prod_div_distrib, prod_pow_eq_pow_sum, total_two]
  rfl

end Lumen.Bins
end
