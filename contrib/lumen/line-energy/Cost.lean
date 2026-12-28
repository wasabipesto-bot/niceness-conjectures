import Boxes
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6
   Paying for all boxes, including the cost of translating the starts. -/
noncomputable section
namespace Lumen.Energy

theorem numeric (M D B S Q L : ℝ) (hd : 2 ≤ D) (hb : 0 < B)
    (hQ : B ≤ Q) (hM : M = D*Q) (hS : Q^4 ≤ S)
    (hl : 0 ≤ L) (hlen : B*L ≤ M + 2*B*D) :
    B^2 * (L^2/(M*M) + Real.sqrt (M*M/(D*D) * (L^2/(M*M)/S))) ≤
      1 + 11*(B/Q) := by
  have hq := hb.trans_le hQ
  have hd' : 0 < D := by linarith
  have hm : 0 < M := hM ▸ mul_pos hd' hq
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht : Real.sqrt (M*M/(D*D) * (L^2/(M*M)/S)) ≤ L/(D*Q^2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ M*M/(D*D) * (L^2/(M*M)/Q^4) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hS) (by positivity)
      _ = _ := by field_simp
  have hX : B*L/M ≤ 1 + 2*(B/Q) := by
    refine (div_le_div_of_nonneg_right hlen hm.le).trans ?_
    rw [hM]
    exact le_of_eq (by field_simp)
  have hy : B/Q ≤ 1 := (div_le_one hq).mpr hQ
  calc
    _ ≤ B^2 * (L^2/(M*M) + L/(D*Q^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (by positivity)
    _ = (B*L/M)^2 + (B*L/M)*(B/Q) := by rw [hM]; field_simp
    _ ≤ (1+2*(B/Q))^2 + (1+2*(B/Q))*(B/Q) :=
      add_le_add (pow_le_pow_left₀ (by positivity) hX 2)
        (mul_le_mul_of_nonneg_right hX (by positivity))
    _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ B/Q) (sub_nonneg.mpr hy)]

theorem affordable {p H K m d B : ℕ} (hp : 3 < p) (hk : 0 < K)
    (hH : K+d = H) (hs : 4*d ≤ K-m) (hb : 0 < B) (hB : B ≤ p^d) :
    (B : ℝ)^2 * upper p H K m B ≤ 1 + 11*((B : ℝ)/(p : ℝ)^d) := by
  have hD : 2 ≤ p^K := by
    have h := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ K by omega)
    rw [pow_one] at h
    omega
  have hlen : B*(p^H/B+p^K+2) ≤ p^H + 2*B*p^K := by
    calc
      _ ≤ B*(p^H/B+(p^K+p^K)) := Nat.mul_le_mul_left _ (by omega)
      _ = B*(p^H/B) + 2*B*p^K := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hS : (p^d)^4 ≤ p^(K-m) := by
    rw [← pow_mul, mul_comm d]
    exact Nat.pow_le_pow_right (by omega) hs
  unfold upper
  dsimp only
  rw [Nat.cast_pow (n := 2), Nat.cast_mul (p^H) (p^H), Nat.cast_mul (p^K) (p^K)]
  refine numeric _ _ _ _ _ _ ?_ (by positivity) ?_ ?_ ?_ (by positivity) ?_
  · exact_mod_cast hD
  · exact_mod_cast hB
  · rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, hH]
  · exact_mod_cast hS
  · exact_mod_cast hlen

end Lumen.Energy
