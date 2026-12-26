import LumenEdges

/- Contributor: Lumen, model GPT-6
   The two rank spacings and the numerical range, issue 185. -/
namespace Lumen.Windows

private theorem cubeRoot {x y : ℤ} (hy : 0 ≤ y) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! hn
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hn hy (by decide))

private theorem sizes {b B m n : ℤ} (hb : 2 ≤ b) (hB : b ≤ B)
    (hm : 0 < m) (hn : 0 < n) (hnB : n ≤ B)
    (size : m^6 ≤ 10000^3*b*B^3) (big : 1000^3*b*B^3 < (m*n)^3) :
    1100 < m ∧ 108 < n ∧ m^2 ≤ 100*n^2 ∧ m^2 ≤ 10000*(b*B) ∧ 10000*(b*B) ≤ m*n^2 := by
  have bp : 0 < b := by omega
  have bp' : 0 < B := by omega
  have hm1 : 1100 < m := by
    by_contra! h
    have hh := pow_le_pow_left₀ (mul_pos hm hn).le
      (mul_le_mul h hnB hn.le (by decide)) 3
    linarith only [big, hh, show 0 < B^3 by positivity, mul_le_mul_of_nonneg_right hb (show 0 ≤ B^3 by positivity)]
  have hmn : m ≤ 10*n := by
    apply le_of_mul_le_mul_left _ hm
    apply cubeRoot (by positivity)
    linarith only [size, big]
  have h2 : m^2 ≤ 100*n^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hmn 2, sq_nonneg n]
  have h3 : m^2 ≤ 10000*(b*B) := by
    apply cubeRoot (by positivity)
    have hbb : b ≤ b^3 := by
      have hh := pow_le_pow_left₀ (by decide) hb 2
      linarith only [mul_le_mul_of_nonneg_right hh bp.le, bp]
    linarith only [size, mul_le_mul_of_nonneg_right hbb (show 0 ≤ B^3 by positivity)]
  refine ⟨hm1, by omega, h2, h3, ?_⟩
  have h4 : m^3 ≤ 1000000*B^2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [hh, size, mul_le_mul_of_nonneg_right hB (show 0 ≤ B^3 by positivity)]
  apply le_of_mul_le_mul_left _ hm
  apply cubeRoot (by positivity)
  have h5 := pow_le_pow_left₀ (show 0 ≤ 1000^3*b*B^3 by positivity) big.le 2
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ b^3*B^3 by positivity)
  have h7 := mul_le_mul_of_nonneg_left hB (show 0 ≤ b^2*B^5 by positivity)
  linarith only [h5, h6, h7, show 0 < b^2*B^6 by positivity]

/-- If the size estimate fails, choose a prefix rank gap t and a column
rank gap p. The two conclusions on t allow both the curvature and
the determinant tests, even if the base grows. -/
theorem scales {b B m n : ℕ} (hb : 2 ≤ b) (hB : b ≤ B) (hnB : n ≤ B)
    (size : m^6 ≤ 10000^3*b*B^3) (big : 1000^3*b*B^3 < (m*n)^3) :
    ∃ t p : ℕ, 0 < t ∧ t < m ∧ 0 < p ∧ 54*p < n ∧ n ≤ 81*p ∧
      4400*((b:ℤ)*B) < (t:ℤ)*n^2 ∧ (t:ℤ)*m^2 ≤ 450000*((b:ℤ)*B) := by
  have hm : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at big
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at big
  obtain ⟨hm1, hn1, hmn, hq, hmn2⟩ := sizes (b := b) (B := B) (m := m) (n := n)
    (by exact_mod_cast hb) (by exact_mod_cast hB) (by omega) (by omega) (by omega)
    (by exact_mod_cast size) (by exact_mod_cast big)
  let p := (n-1)/54
  let t := 4400*(b*B)/(n^2)+1
  have hn2 : 0 < n^2 := by positivity
  have ht : 4400*((b:ℤ)*B) < (t:ℤ)*n^2 := by
    have h : 4400*(b*B) < t*n^2 := (Nat.div_lt_iff_lt_mul hn2).mp (by dsimp [t]; omega)
    exact_mod_cast h
  have hu : ((t:ℤ)-1)*n^2 ≤ 4400*((b:ℤ)*B) := by
    dsimp [t]
    rw [add_sub_cancel_right]
    exact_mod_cast Nat.div_mul_le_self (4400*(b*B)) (n^2)
  have bp : (0:ℤ) < b*B := by
    have hb0 : 0 < b := by omega
    have hB0 : 0 < B := by omega
    positivity
  have ht0 : 0 < t := Nat.succ_pos _
  have htm : t < m := by
    by_contra! h
    have h1 : 10*(m:ℤ) ≤ 11*((t:ℤ)-1) := by omega
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n:ℤ)), hu, hmn2, bp]
  refine ⟨t, p, ht0, htm, by dsimp [p]; omega,
    by dsimp [p]; omega, by dsimp [p]; omega, ht, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hmn (show 0 ≤ (t:ℤ)-1 by omega),
    hu, hq, bp]

theorem curvature {q A n p t : ℤ} (hq : 0 < q) (ht : 0 < t) (hn : 0 < n)
    (hnp : n ≤ 81*p) (ha : 3*t ≤ A) (hs : 4400*q < t*n^2) : 2*q < A*p^2 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hnp 2) ht.le
  linarith only [hs, h, mul_le_mul_of_nonneg_right ha (sq_nonneg p), hq]

theorem smallSpan {q B A m n p t : ℤ} (hq : 0 < q) (hB : 0 < B) (hm : 0 < m)
    (hn : 0 < n) (ha : 0 < A) (hnp : n ≤ 81*p) (hma : m*A ≤ 6*t*q)
    (ht : t*m^2 ≤ 450000*q) (big : 1000^3*q*B^2 < (m*n)^3)
    (δ : ℤ) (hδ : 0 ≤ δ) (hs : 9*p*δ ≤ B) : A*δ^3 ≤ 2*q*B := by
  have hl : 2187*t*B^2 ≤ m*n^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg B), big, show 0 < q*B^2 by positivity]
  have h1 : n*δ ≤ 9*B := by linarith only [mul_le_mul_of_nonneg_right hnp hδ, hs]
  have h2 := pow_le_pow_left₀ (mul_nonneg hn.le hδ) h1 3
  apply le_of_mul_le_mul_left _ (show 0 < m*n^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos hm ha).le,
    mul_le_mul_of_nonneg_right hma (show 0 ≤ B^3 by positivity),
    mul_le_mul_of_nonneg_right hl (mul_pos hq hB).le]

end Lumen.Windows
