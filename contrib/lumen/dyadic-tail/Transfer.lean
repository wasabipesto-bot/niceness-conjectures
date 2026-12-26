import Tree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6
   Transfer an ordered-sample test to shorter trees with a larger excluded set.
   "tree" and "letters" come from the Lean file of PR 158. -/

open Finset Lumen.Tail
namespace Lumen.Dyadic

def allowed (b j : ℕ) (A : Finset ℕ) :=
  (tree b j).filter fun v => Disjoint (letters b v j).toFinset A

def values {n : ℕ} (z : Fin n → ℕ) : Finset ℕ := univ.image z

def available {n : ℕ} (b j v : ℕ) (Z : Finset (Fin n → ℕ)) :=
  Z.filter fun z => Disjoint (letters b v j).toFinset (values z)

theorem exchange {n : ℕ} (b j : ℕ) (A : Finset ℕ) (Z : Finset (Fin n → ℕ))
    (ψ : (Fin n → ℕ) → ℝ) :
    (∑ v ∈ allowed b j A, ∑ z ∈ available b j v Z, ψ z) =
      ∑ z ∈ Z, (#(allowed b j (A ∪ values z)) : ℝ) * ψ z := by
  unfold available
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter]
  have e : ((allowed b j A).filter fun v =>
      Disjoint (letters b v j).toFinset (values z)) = allowed b j (A ∪ values z) := by
    ext v
    simp [allowed, and_assoc]
  rw [e, sum_const, nsmul_eq_mul]

theorem balance {K k n : ℕ} :
    K.descFactorial n * (K-n).descFactorial k =
    K.descFactorial k * (K-k).descFactorial n := by
  have e₁ := Nat.descFactorial_mul_descFactorial (n := K) (k := n) (m := n+k) (by omega)
  have e₂ := Nat.descFactorial_mul_descFactorial (n := K) (k := k) (m := n+k) (by omega)
  rw [Nat.add_sub_cancel_left] at e₁
  rw [Nat.add_sub_cancel] at e₂
  rw [mul_comm, e₁, mul_comm (K.descFactorial k), e₂]

theorem enlargement {n : ℕ} (b : ℕ) (A : Finset ℕ) (ha : A ⊆ range b)
    (z : Fin n → ℕ) (hz : Function.Injective z) (hf : values z ⊆ range b \ A) :
    b - #(A ∪ values z) = b - #A - n ∧ n ≤ b - #A := by
  have hd : Disjoint A (values z) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hf hy)).2 hx
  have he : #(values z) = n := by simp [values, card_image_of_injective _ hz]
  have hc := card_le_card hf
  rw [card_sdiff_of_subset ha, card_range, he] at hc
  rw [card_union_of_disjoint hd, he]
  omega

/-- Cleared of denominators. Divide by (K)_(2j), (K−2j)_n and (K)_n
    to recover the normalized inequality for a nonnegative test. -/
theorem transfer {n : ℕ} (b j : ℕ) (A : Finset ℕ)
    (Z : Finset (Fin n → ℕ)) (ψ : (Fin n → ℕ) → ℝ)
    (ha : A ⊆ range b)
    (hz : ∀ z ∈ Z, Function.Injective z ∧ values z ⊆ range b \ A)
    (hp : ∀ z ∈ Z, 0 ≤ ψ z) (R : ℝ)
    (hr : ∀ z ∈ Z, (#(allowed b j (A ∪ values z)) : ℝ) * (b:ℝ)^j ≤
      R * ((b - #(A ∪ values z)).descFactorial (2*j) : ℝ)) :
    (∑ v ∈ allowed b j A, ∑ z ∈ available b j v Z, ψ z) * (b:ℝ)^j *
       ((b - #A).descFactorial n : ℝ) ≤
      R * ((b - #A).descFactorial (2*j) : ℝ) *
        ((b - #A - 2*j).descFactorial n : ℝ) * (∑ z ∈ Z, ψ z) := by
  rw [exchange, sum_mul, sum_mul, mul_sum]
  refine sum_le_sum fun z h => ?_
  obtain ⟨he,_⟩ := enlargement b A ha z (hz z h).1 (hz z h).2
  have H := hr z h
  rw [he] at H
  have E := congrArg (fun x : ℕ => (x : ℝ)) (balance (K := b - #A) (k := 2*j) (n := n))
  push_cast at E
  have L := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H (hp z h)) (Nat.cast_nonneg (α := ℝ) ((b - #A).descFactorial n))
  convert L using 1
  · ring
  · rw [mul_assoc R, ← E]
    ring

#print axioms exchange
#print axioms transfer
end Lumen.Dyadic
