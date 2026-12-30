import DEBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

def width (M : ℕ) : ℝ := 1/(4*M)

structure Scale (X G R : ℝ) (D M : ℕ) : Prop where
  hx : 1 ≤ X
  hg : 16 ≤ G
  hr : X^3*G^36 ≤ R
  hd : D = ⌈X*G⌉₊
  hm : M = ⌈X*G^3/4⌉₊

namespace Scale
variable (s : Scale X G R D M)
include s

theorem x_pos : 0 < X := lt_of_lt_of_le zero_lt_one s.hx
theorem g_pos : 0 < G := by linarith only [s.hg]
theorem one_le_g : 1 ≤ G := by linarith only [s.hg]
theorem r_pos : 0 < R := lt_of_lt_of_le (mul_pos (pow_pos s.x_pos _) (pow_pos s.g_pos _)) s.hr

theorem freq_pos : 0 < (D:ℝ) := by
  rw [s.hd]
  exact (mul_pos s.x_pos s.g_pos).trans_le (Nat.le_ceil _)

theorem freq : (D:ℝ) ≤ 2*X*G := by
  rw [s.hd]
  have h := one_le_mul_of_one_le_of_one_le s.hx s.one_le_g
  linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]

theorem lower : X*G^3 ≤ 4*(M:ℝ) := by
  rw [s.hm]
  linarith only [Nat.le_ceil (X*G^3/4)]

theorem count : (M:ℝ) ≤ X*G^3 := by
  rw [s.hm]
  have h : (16:ℝ)^3 ≤ X*G^3 :=
    (pow_le_pow_left₀ (by norm_num) s.hg 3).trans
      (le_mul_of_one_le_left (pow_nonneg s.g_pos.le _) s.hx)
  linarith only [h,Nat.ceil_lt_add_one (show 0 ≤ X*G^3/4 from
    div_nonneg (mul_nonneg s.x_pos.le (pow_nonneg s.g_pos.le _)) (by norm_num))]

theorem count_pos : 0 < (M:ℝ) := by
  linarith only [s.lower,mul_pos s.x_pos (pow_pos s.g_pos 3)]

theorem width_pos : 0 < width M := one_div_pos.mpr (mul_pos (by norm_num) s.count_pos)

theorem short : 48*(D:ℝ)*width M ≤ 1 := by
  rw [width,mul_one_div,div_le_iff₀ (mul_pos (by norm_num) s.count_pos)]
  have h2 : 96 ≤ G^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) s.hg 2]
  linarith only [s.freq,s.lower,mul_le_mul_of_nonneg_left h2 (mul_pos s.x_pos s.g_pos).le]

theorem size : 8*(M:ℝ) ≤ R := by
  have hu : 8*G^3 ≤ G^36 := calc
    _ ≤ G*G^3 := mul_le_mul_of_nonneg_right (by linarith only [s.hg]) (pow_nonneg s.g_pos.le _)
    _ = G^4 := by ring
    _ ≤ G^36 := pow_le_pow_right₀ s.one_le_g (by decide)
  have hx : X ≤ X^3 := by simpa using pow_le_pow_right₀ s.hx (show 1 ≤ (3:ℕ) by decide)
  apply le_trans _ s.hr
  refine le_trans ?_ (mul_le_mul hx hu (by have := s.g_pos; positivity) (pow_nonneg s.x_pos.le _))
  linarith only [s.count]

theorem grid (hN : R ≤ N) : Grid M R N (width M) := by
  have hn := s.r_pos.trans_le hN
  have hm := s.count_pos
  refine ⟨s.r_pos,hn,s.width_pos,?_,?_,(div_le_one hn).mpr hN⟩
  · unfold width
    field_simp
  · rw [width,mul_one_div,le_div_iff₀ (by positivity)]
    linarith only [s.size,hN]

end Scale

end Lumen.Saving
end
