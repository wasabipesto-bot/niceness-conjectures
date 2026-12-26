import LumenPacking
import Mathlib.Data.Finset.Sort

/- Contributor: Lumen, model GPT-6
   Selection by rank on both sides, issue 185. -/
namespace Lumen.Windows

/-- A gap at most the average. Integer version with no division. -/
theorem gap (g : ℕ → ℤ) (t : ℕ) (ht : 0 < t) :
    ∃ i < t, (t:ℤ)*(g (i+1)-g i) ≤ g t-g 0 := by
  by_contra! h
  have aux (k : ℕ) (hk : k ≤ t) : (k:ℤ)*(g t-g 0) + k ≤ (t:ℤ)*(g k-g 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : g t-g 0+1 ≤ (t:ℤ)*(g (k+1)-g k) := by have := h k hk; omega
      push_cast
      linarith only [ih (by omega), h1]
  have := aux t le_rfl
  omega

def rank (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem rankMem (S : Finset ℕ) {i : ℕ} (h : i < S.card) : rank S i ∈ S := by
  rw [rank, dite_eq_left h]
  exact S.orderEmbOfFin_mem _ _

theorem rankGap (S : Finset ℕ) (i j : ℕ) (h : i ≤ j) (hj : j < S.card) :
    (rank S i : ℤ) + ↑(j-i) ≤ rank S j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases hi : i ≤ j
    · have step : rank S j < rank S (j+1) := by
        rw [rank, rank, dite_eq_left (by omega : j < S.card), dite_eq_left hj]
        exact (S.orderEmbOfFin rfl).strictMono (show (⟨j,by omega⟩ : Fin S.card) <
          ⟨j+1,hj⟩ from Nat.lt_succ_self j)
      have := ih hi (by omega)
      omega
    · simp [show i = j+1 by omega]

theorem pair (S : Finset ℕ) (q : ℤ) (h : ∀ x ∈ S, (x:ℤ) ≤ q)
    (t : ℕ) (ht : 0 < t) (htm : t < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, (t:ℤ) ≤ (y:ℤ)-x ∧ (S.card:ℤ)*((y:ℤ)-x) ≤ 2*t*q := by
  let k := (S.card-1)/t
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have kr : k*t < S.card := by have := Nat.div_mul_le_self (S.card-1) t; dsimp [k]; omega
  have km : (S.card:ℤ) ≤ 2*(t:ℤ)*k := by
    have hh := Nat.mod_lt (S.card-1) ht
    have hr := Nat.mod_add_div (S.card-1) t
    have hu : S.card ≤ 2*t*k := by
      rw [mul_assoc]
      change 1 ≤ (S.card-1)/t at hk
      have hh' := Nat.mul_le_mul_left t hk
      dsimp [k]
      omega
    exact_mod_cast hu
  obtain ⟨i, hi, hg⟩ := gap (fun i => (rank S (i*t):ℤ)) k hk
  rw [Nat.add_mul, one_mul] at hg
  have hj : i*t + t < S.card := by
    have := Nat.mul_le_mul_right t (show i+1 ≤ k from hi)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hx := rankMem S (show i*t < S.card by omega)
  have hy := rankMem S hj
  have hl : (t:ℤ) ≤ (rank S (i*t+t):ℤ)-rank S (i*t) := by
    have := rankGap S (i*t) (i*t+t) (by omega) hj
    omega
  refine ⟨_, hx, _, hy, hl, ?_⟩
  have hu : (k:ℤ)*((rank S (i*t+t):ℤ)-rank S (i*t)) ≤ q := by
    have := h _ (rankMem S kr)
    omega
  have hn : 0 ≤ (rank S (i*t+t):ℤ)-rank S (i*t) := by omega
  linarith only [mul_le_mul_of_nonneg_right km hn,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(t:ℤ) by positivity)]

theorem pack {q B A L C : ℤ} (hq : 0 < q) (ha : 0 < A)
    (p n : ℕ) (hp : 0 < p) (hn : 54*p < n)
    (hpq : 2*q < A*(p:ℤ)^2)
    (cube : ∀ δ : ℤ, 0 ≤ δ → 9*(p:ℤ)*δ ≤ B → A*δ^3 ≤ 2*q*B)
    (F : ℕ → Point q B A L C)
    (span : (F (54*p)).x - (F 0).x ≤ B)
    (inc : ∀ i j, i ≤ j → j < n → (F i).x + ↑(j-i) ≤ (F j).x) : False := by
  let y := fun i => (F i).x
  have lt (i j : ℕ) (h : i < j) (hj : j < n) : y i < y j := by
    dsimp [y]
    have := inc i j h.le hj
    omega
  have le (i j : ℕ) (h : i ≤ j) (hj : j < n) : y i ≤ y j := by
    dsimp [y]
    have := inc i j h hj
    omega
  obtain ⟨k, hk, hs⟩ := gap (fun i => y (i*(6*p))) 9 (by decide)
  let r := k*(6*p)
  have hr : r+6*p ≤ 54*p := by
    have := Nat.mul_le_mul_right (6*p) (show k+1 ≤ 9 from hk)
    rw [Nat.add_mul, one_mul, ← Nat.mul_assoc 9 6 p] at this
    exact this
  rw [Nat.add_mul, one_mul, ← Nat.mul_assoc 9 6 p, Nat.zero_mul] at hs
  have hs' : 9*(y (r+6*p)-y r) ≤ B := by
    apply le_trans _ span
    push_cast at hs
    exact hs
  have small (a : ℕ) (al : r ≤ a) (ar : a ≤ r+4*p) :
      ∃ i, a ≤ i ∧ i+2 ≤ a+2*p ∧ A*(y (i+2)-y i)^3 ≤ 2*q*B := by
    obtain ⟨i, hi, h⟩ := gap (fun j => y (a+2*j)) p hp
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mul_zero, Nat.add_zero a] at h
    refine ⟨a+2*i, by omega, by omega, cube _ ?_ ?_⟩
    · exact sub_nonneg.mpr (lt _ _ (by omega) (by omega)).le
    · have yl : y r ≤ y a := by
        have := inc r a al (by omega)
        dsimp [y]; omega
      have yr : y (a+2*p) ≤ y (r+6*p) := by
        have := inc (a+2*p) (r+6*p) (by omega) (by omega)
        dsimp [y]; omega
      linarith only [hs', h, yl, yr]
  obtain ⟨i, il, ir, hi⟩ := small r le_rfl (by omega)
  obtain ⟨j, jl, jr, hj⟩ := small (r+4*p) (by omega) le_rfl
  apply Point.exclude hq ha p (by positivity) hpq
    (F i) (F (i+1)) (F (i+2)) (F (r+2*p)) (F (r+3*p)) (F (r+4*p))
    (F j) (F (j+1)) (F (j+2)) _ _ _ _ _ _ _ _ _ hi hj
  · exact lt _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · exact le _ _ (by omega) (by omega)
  · simpa only [show r+3*p-(r+2*p) = p by omega] using
      inc (r+2*p) (r+3*p) (by omega) (by omega)
  · simpa only [show r+4*p-(r+3*p) = p by omega] using
      inc (r+3*p) (r+4*p) (by omega) (by omega)
  · exact le _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · have l := inc r i il (by omega)
    have u := inc (j+2) (r+6*p) (by omega) (by omega)
    dsimp [y] at hs'
    omega

end Lumen.Windows
