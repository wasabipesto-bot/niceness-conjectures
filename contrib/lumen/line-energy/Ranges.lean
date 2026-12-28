import Bound

/- Contributor: Lumen, model GPT-6
   Two choices of block length, with explicit lower cutoffs on the depth. -/
noncomputable section
namespace Lumen.Energy

variable {p R k r m c a₀ A : ℕ}

theorem short_budget (hp : 0 < p) (hR : R^2 ≤ p^15)
    (hm : 100*m ≤ r+m) (hk : k < m) :
    (p*R)^m * p^k ≤ p^(((r+m)/2-m)/5) := by
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  have he : (p*R)^2 ≤ p^17 := by
    rw [mul_pow, show (17:ℕ) = 2+15 by decide, pow_add]
    exact Nat.mul_le_mul_left _ hR
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, ← pow_mul p k, ← pow_mul p (((r+m)/2-m)/5)]
  calc
    _ ≤ (p^17)^m * p^(k*2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he m)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)

theorem wide_budget (hp : 0 < p) (hR : R ≤ p^A)
    (hm : (100*(A+1))*m ≤ r+m) (hk : k < m) :
    (p*R)^m * p^k ≤ p^(((r+m)/2-m)/5) := by
  have he : p*R ≤ p^(A+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ hR
  have hu : m ≤ (A+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc] at hm
  calc
    _ ≤ (p^(A+1))^m * p^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he m)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)

theorem decay {N i : ℕ} {x : ℝ} (hp : 5 ≤ p) (hx : x^2 ≤ 89 / (p : ℝ)^k)
    (hk : 3 ≤ k) (hi : i ≤ (k-3)*(2*N)) :
    x^(4*N) ≤ 1 / (p : ℝ)^i := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₃ : (89 : ℝ) ≤ (p : ℝ)^3 := by
    have hp₅ : 5 ≤ p := by omega
    have ht : (5 : ℝ) ≤ p := by exact_mod_cast hp₅
    exact (by norm_num : (89:ℝ) ≤ 5^3).trans (pow_le_pow_left₀ (by norm_num) ht 3)
  have h : x^2 ≤ 1 / (p : ℝ)^(k-3) := by
    refine hx.trans ((div_le_div_of_nonneg_right hp₃ (by positivity)).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, Nat.add_sub_of_le hk, one_mul]
  rw [show 4*N = 2*(2*N) by omega, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h (2*N)).trans ?_
  rw [div_pow, one_pow, ← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hp₁ hi)

variable [NeZero p] [NeZero R]

theorem first_range (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p) (hc : p.Coprime R)
    (hR : R^2 ≤ p^15) (hm : m = (r+m)/100) (hk : k < m) (hl : m-k ≤ 801)
    (hdepth : 160900 ≤ r+m) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖correl p R r m k c a₀ G f‖^400 ≤ 1 / (p : ℝ)^(r+m) := by
  have hs := short_budget hp.pos hR (r := r) (by omega) hk
  exact decay (N := 100) hp' (projection_bound hp (by omega) ha hc (by omega)
    hk hi hs G hG f hf) (by omega) (by omega)

theorem second_range (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p) (hc : p.Coprime R)
    (hR : R ≤ p^9) (hm : m = (r+m)/1000) (hk : k < m) (hl : m-k ≤ 1130)
    (hdepth : 2267000 ≤ r+m) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖correl p R r m k c a₀ G f‖^4000 ≤ 1 / (p : ℝ)^(r+m) := by
  have hs := wide_budget hp.pos hR (r := r) (by omega) hk
  exact decay (N := 1000) hp' (projection_bound hp (by omega) ha hc (by omega)
    hk hi hs G hG f hf) (by omega) (by omega)

end Lumen.Energy
