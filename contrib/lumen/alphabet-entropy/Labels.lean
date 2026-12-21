import Budget

/- Contributor: Lumen, model GPT-6. A correction bit for each misclassified label. -/
open Finset
namespace Lumen.Alphabet
noncomputable section

def pos (x : ℝ) : ℕ := ⌊2*x⌋₊
def recenter (x : ℝ) := ((pos x : ℝ) - pos (-x))/2

theorem scalar (x : ℝ) :
    (pos x : ℝ) + pos (-x) + 4*(x-recenter x)^2 ≤ 2*|x| := by
  have aux (y : ℝ) (hy : 0 ≤ y) :
      (pos y : ℝ) + pos (-y) + 4*(y-recenter y)^2 ≤ 2*|y| := by
    have hn : pos (-y) = 0 := Nat.floor_eq_zero.mpr (by linarith)
    unfold recenter
    rw [hn, Nat.cast_zero, abs_of_nonneg hy]
    have h : (pos y : ℝ) ≤ 2*y := Nat.floor_le (by positivity)
    have h' : 2*y < (pos y : ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'.le)]
  rcases le_total 0 x with h|h
  · exact aux _ h
  · have t := aux (-x) (by linarith)
    unfold recenter at *
    rw [neg_neg, abs_neg] at t
    linarith

def bit (v : ℝ) : Bool := decide (1/2 ≤ v)
def err (a : Bool) (v : ℝ) : ℕ := if bit v = a then 0 else 1
def indicator (a : Bool) : ℝ := if a then 1 else 0

theorem correction (a : Bool) (v : ℝ) :
    (err a v : ℝ) ≤ 4*(indicator a-v)^2 := by
  unfold err bit indicator
  by_cases h : 1/2 ≤ v
  · rw [decide_eq_true h]
    cases a <;> norm_num <;> nlinarith [sq_nonneg (v-1)]
  · rw [decide_eq_false h]
    cases a <;> norm_num <;> nlinarith [sq_nonneg (v-1)]

theorem approximate {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (label : A → I → Bool) (hinj : Function.Injective label)
    (coeff : A → J → ℝ) (read : (J → ℝ) → I → ℝ)
    (extra : A → ℝ)
    (hread : ∀ a v, ∑ i, (err (label a i) (read v i) : ℝ) ≤
      4 * ∑ j, (coeff a j-v j)^2 + extra a)
    (K : ℝ) (short : ∀ a, 2 * ∑ j, |coeff a j| + extra a ≤ K)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (Fintype.card A : ℝ)*x^⌊K⌋₊ ≤ (1/(1-x))^(2*Fintype.card J+Fintype.card I) := by
  classical
  let vec (a : A) (j : J) := recenter (coeff a j)
  let code (a : A) : (J ⊕ J) ⊕ I → ℕ :=
    Sum.elim (Sum.elim (fun j => pos (coeff a j)) (fun j => pos (-coeff a j)))
      (fun i => err (label a i) (read (vec a) i))
  have inj : Function.Injective code := by
    intro a b hab
    have he : vec a = vec b := by
      funext j
      unfold vec recenter
      have hp : pos (coeff a j) = pos (coeff b j) := congrFun hab (.inl (.inl j))
      have hn : pos (-coeff a j) = pos (-coeff b j) := congrFun hab (.inl (.inr j))
      rw [hp, hn]
    apply hinj
    funext i
    have hi : err (label a i) (read (vec a) i) = err (label b i) (read (vec b) i) :=
      congrFun hab (.inr i)
    rw [he] at hi
    have unique (u v : Bool) (z : ℝ) (h : err u z = err v z) : u = v := by
      unfold err at h
      cases u <;> cases v <;> cases ht : bit z <;> simp [ht] at h ⊢
    exact unique _ _ _ hi
  have cost (a : A) : ∑ u, code a u ≤ ⌊K⌋₊ := by
    have h1 := sum_le_sum (s := univ) (fun (j : J) _ => scalar (coeff a j))
    simp only [sum_add_distrib, ← mul_sum] at h1
    have h3 := hread a (vec a)
    have h4 := short a
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    apply Nat.le_floor
    push_cast
    simp only [code, Sum.elim_inl, Sum.elim_inr]
    unfold vec at *
    linarith
  have t := budget code inj ⌊K⌋₊ cost x hx hx1
  rw [Fintype.card_sum, Fintype.card_sum, ← two_mul] at t
  exact t

theorem encode {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (label : A → I → Bool) (hinj : Function.Injective label)
    (coeff : A → J → ℝ) (read : (J → ℝ) → I → ℝ)
    (hread : ∀ a v, ∑ i, (indicator (label a i) - read v i)^2 ≤
      ∑ j, (coeff a j-v j)^2)
    (K : ℝ) (short : ∀ a, 2 * ∑ j, |coeff a j| ≤ K)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (Fintype.card A : ℝ)*x^⌊K⌋₊ ≤ (1/(1-x))^(2*Fintype.card J+Fintype.card I) := by
  apply approximate label hinj coeff read (fun _ => 0) _ K (by simpa) x hx hx1
  intro a v
  rw [add_zero]
  have h := sum_le_sum (s := univ) (fun (i : I) _ => correction (label a i) (read v i))
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hread a v) (by norm_num))

#print axioms approximate
#print axioms encode
end
end Lumen.Alphabet
