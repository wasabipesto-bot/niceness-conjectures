import Across

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Hits
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

def likelihood (d : Path p R) (j t : ℕ) : ℝ :=
  ∏ i ∈ range t, rate d (j+i) (d (j+i))

theorem positive_or_zero (d : Path p R) (j t : ℕ) : 0 ≤ likelihood d j t :=
  prod_nonneg fun _ _ => rate_nonneg ..

theorem extend_legal {d : Path p R} {j t : ℕ} (hd : legal d j)
    (h : likelihood d j t ≠ 0) : legal d (j+t) := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    unfold likelihood at h
    rw [prod_range_succ] at h
    refine legal_succ.mpr ⟨ih (left_ne_zero_of_mul h), ?_⟩
    change fresh d (j+t) (d (j+t))
    by_contra he
    simp [rate, he] at h

theorem coarse {d : Path p R} {j t : ℕ} (hd : legal d j) (hs : under d j)
    (hp : 3*(p/2 + 2*l) ≤ 2*p) (ht : t ≤ 2*l) :
    likelihood d j t ≤ 3^t := by
  induction t with
  | zero => simp [likelihood]
  | succ t ih =>
    unfold likelihood
    rw [prod_range_succ, pow_succ]
    by_cases he : likelihood d j t = 0
    · unfold likelihood at he
      rw [he,zero_mul]
      positivity
    exact mul_le_mul (ih (by omega)) (at_most_three (by omega) (by omega) hs
      (extend_legal hd he) hp _) (rate_nonneg ..) (by positivity)

theorem agree_likelihood {d e : Path p R} {j t : ℕ} (ha : agree d e (j+t)) :
    likelihood d j t = likelihood e j t := by
  refine prod_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [rate_eq (show agree d e (j+i) from fun a h => ha a (by omega)), ha (j+i) (by omega)]

theorem pair_step (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ)
    {j t : ℕ} (he : j+t = 2*r+2*k) :
    likelihood (path x (turn w k a b)) j (t+2) =
      likelihood (path x w) j t * density x (turn w k a b) k := by
  have ha : agree (path x (turn w k a b)) (path x w) (j+t) := he.symm ▸
    (show agree _ _ _ from freeze x w hk.le a b)
  rw [← agree_likelihood ha]
  unfold likelihood density
  rw [prod_range_succ, prod_range_succ, Nat.add_succ, he, mul_assoc]

/-- Move all factors to the endpoint, including those of the final pair. -/
theorem weighted_roll (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (f : Words p R m → ℂ) {j t : ℕ} (he : j+t = 2*r+2*k) :
    (likelihood (path x w) j t : ℂ) * run x f l k w =
      roll (fun v => (likelihood (path x v) j (t+2*l) : ℂ) * f v) l k w := by
  induction l generalizing w k t with
  | zero => simp [run, roll]
  | succ l ih =>
    rw [run, roll, mul_expect, show t+2*(l+1) = t+2+2*l by omega]
    apply expect_congr rfl
    intro a _
    rw [mul_expect]
    apply expect_congr rfl
    intro b _
    rw [← ih _ (by omega : k+1+l ≤ m) (by omega : j+(t+2)=2*r+2*(k+1)),
      pair_step _ _ (by omega : k < m) _ _ he, Complex.ofReal_mul, mul_assoc]

theorem endpoint (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (f : Words p R m → ℂ) :
    run x f l k w =
      roll (fun v => (likelihood (path x v) (2*r+2*k) (2*l) : ℂ) * f v) l k w := by
  simpa only [likelihood, range_zero, prod_empty, Complex.ofReal_one, one_mul, zero_add] using
    weighted_roll x w hk f (j := 2*r+2*k) (t := 0) rfl

end Lumen.Hits
end
