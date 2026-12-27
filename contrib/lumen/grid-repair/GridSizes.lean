import LumenWindows

/- Contributor: Lumen, model GPT-6
   Scale calculations for issue 189 at B = b². All powers of b retained. -/
namespace Lumen.Grid

variable {b K M m n V W : ℕ}

theorem box (hb : 1 ≤ b) (hk : 0 < K) (hK : K^6 ≤ b)
    (hm : m^6 ≤ b^10*M^3) (hM : M ≤ 2*K) (hn : n ≤ (4*K+1)^2) :
    (m*n)^3 ≤ 1000^3*b^7 := by
  have hu : n ≤ 25*K^2 := by
    have h0 := Nat.pow_le_pow_left (show 4*K+1 ≤ 5*K by omega) 2
    linarith only [hn, h0]
  have h1 : K^15 ≤ b^4 := by
    have hh := Nat.pow_le_pow_left hK 4
    linarith only [hh, Nat.pow_le_pow_right hk (by decide : 15 ≤ 24)]
  by_contra! h
  have hh := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
  have h2 := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 3))
  linarith only [hh, Nat.mul_le_mul h2 (Nat.pow_le_pow_left hu 6),
    Nat.mul_le_mul_left (b^10) h1, Nat.one_le_pow 14 b hb]

private theorem lower (hb : 1 ≤ b) (hM : 1 ≤ M) (hK : K^6 ≤ b)
    (hm : m^6 ≤ b^10*M^3) (big : 1000^3*b^7 < (m*n)^3) :
    16000*b^3 ≤ m*n^2*M^2 ∧ 10^9*b^3*K^2 ≤ m*n^3*M ∧
    10^15*b^5 ≤ m*n^5*M^2 := by
  have h1 := Nat.pow_le_pow_left big.le 4
  have h2 := Nat.pow_le_pow_left big.le 3
  have h3 := Nat.pow_le_pow_left big.le 5
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : (6:ℕ) ≠ 0)
    have hu := Nat.mul_le_mul hm hh.le
    have hr := Nat.mul_le_mul_left (m^12*n^12) (Nat.pow_le_pow_right hM (by decide : 3 ≤ 12))
    linarith only [hu, hr, Nat.mul_le_mul_right (M^3) h1,
      show 0 < b^28*M^3 by positivity]
  · by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : (3:ℕ) ≠ 0)
    have hu := Nat.mul_lt_mul_of_pos_left hh (show 0 < b^10*M^3 by positivity)
    have ht := Nat.mul_le_mul_right (m^3*n^9*M^3) hm
    linarith only [hu, ht, Nat.mul_le_mul_right (M^3) h2,
      Nat.mul_le_mul_left (b^19*M^3) hK,
      Nat.mul_le_mul_right (M^3) (Nat.pow_le_pow_right hb (by decide : 20 ≤ 21))]
  · by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : (3:ℕ) ≠ 0)
    have hu := Nat.mul_lt_mul_of_pos_left hh (show 0 < (b^10*M^3)^2 by positivity)
    have ht := Nat.mul_le_mul_right (m^3*n^15*M^6) (Nat.pow_le_pow_left hm 2)
    linarith only [hu, ht, Nat.mul_le_mul_right (M^6) h3]

private theorem allowances (hb : 1 ≤ b) (hM : 1 ≤ M)
    (hk : 0 < K) (hK : K^6 ≤ b) (hm : m^6 ≤ b^10*M^3)
    (big : 1000^3*b^7 < (m*n)^3) (hV : M ≤ V)
    (hv : V*W ≤ b^2) (hw : M*W ≤ b*K) :
    16000*b^3 ≤ m*n^2*V^2 ∧ 10368*V^2*W^3 ≤ b^2*m*n^3 ∧
    10368*8000*b^3*W^3 ≤ b^2*m*n^5 := by
  obtain ⟨h1,h2,h3⟩ := lower hb hM hK hm big
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV 2)), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hM
    have h4 := Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hw
    linarith only [h4, Nat.mul_le_mul_left (b^2) h2,
      Nat.mul_le_mul_left (b^5) (Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)),
      show 0 ≤ b^5*K by omega]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < M^3 by positivity)
    have h4 : K^3 ≤ b := (Nat.pow_le_pow_right hk (by decide : 3 ≤ 6)).trans hK
    linarith only [Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hw 3),
      Nat.mul_le_mul_left (b^6) h4, Nat.mul_le_mul_left (b^2*M) h3,
      Nat.mul_le_mul_left (b^7) hM, show 0 ≤ b^7 by omega]

theorem scales (hb : 1 ≤ b) (hM : 1 ≤ M)
    (hk : 0 < K) (hK : K^6 ≤ b) (hm : m^6 ≤ b^10*M^3)
    (big : 1000^3*b^7 < (m*n)^3) (hV : M ≤ V)
    (hv : V*W ≤ b^2) (hw : M*W ≤ b*K) (hm2 : 3 ≤ m) (hn : 55 ≤ n) :
    ∃ k p : ℕ, 0 < k ∧ k < m ∧ 0 < p ∧ 54*p < n ∧ n ≤ 108*p ∧
      8000*b^3 < k*n^2*V^2 ∧ 5184*k*V^2*W^3 ≤ b^2*m*n^3 := by
  obtain ⟨h1, h2, h3⟩ := allowances hb hM hk hK hm big hV hv hw
  let k := 8000*b^3/(n^2*V^2)+1
  let p := (n-1)/54
  have hn0 : 0 < n := by omega
  have hv0 : 0 < V := by omega
  have hs : 8000*b^3 < k*n^2*V^2 := by
    rw [mul_assoc k]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^2*V^2)).mp (Nat.lt_succ_self _)
  have ht : k*n^2*V^2 ≤ 8000*b^3+n^2*V^2 := by
    rw [mul_assoc k]
    dsimp [k]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hkm : k < m := by
    by_contra! h
    have hu := Nat.mul_le_mul_right (n^2*V^2) h
    linarith only [h1, ht, hu, Nat.mul_le_mul_right (n^2*V^2) hm2,
      show 0 < n^2*V^2 by positivity]
  refine ⟨k,p,Nat.succ_pos _,hkm,by dsimp [p]; omega,by dsimp [p]; omega,
    by dsimp [p]; omega,hs,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  linarith only [Nat.mul_le_mul_right (W^3) ht, Nat.mul_le_mul_left (n^2) h2, h3]

theorem curve {a k p : ℤ} (hk : 0 < k) (v n b : ℤ) (hn : 0 < n)
    (h : n ≤ 108*p) (hv : 0 < v) (ha : 3*k*v^2 ≤ a)
    (hs : 8000*b^3 < k*n^2*v^2) : 2*b^3 < a*p^2 := by
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le h 2)
    (show 0 ≤ k*v^2 by positivity)
  linarith only [hu, hs, mul_le_mul_of_nonneg_right ha (sq_nonneg p),
    show 0 < k*n^2*v^2 by positivity]

theorem cube {b a n p m k v w : ℤ} (hb : 0 < b) (hm : 0 < m)
    (hn : 0 < n) (ha : 0 < a) (hnp : n ≤ 108*p) (hma : m*a ≤ 6*k*b^3*v^2)
    (hl : 5184*k*v^2*w^3 ≤ b^2*m*n^3) (δ : ℤ) (hδ : 0 ≤ δ)
    (hs : 9*p*δ ≤ w) : a*δ^3 ≤ 2*b^3*b^2 := by
  have h1 : n*δ ≤ 12*w := by linarith only [mul_le_mul_of_nonneg_right hnp hδ, hs]
  have hw : 0 ≤ w := by linarith only [h1, mul_nonneg hn.le hδ]
  have h2 := pow_le_pow_left₀ (mul_nonneg hn.le hδ) h1 3
  apply le_of_mul_le_mul_left _ (show 0 < m*n^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos hm ha).le,
    mul_le_mul_of_nonneg_right hma (show 0 ≤ w^3 by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ b^3 by positivity)]

end Lumen.Grid
