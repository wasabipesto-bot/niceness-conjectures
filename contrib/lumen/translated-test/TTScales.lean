import TTFloor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translated
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing Lumen.DigitCenter Lumen.Saving
open scoped BigOperators Classical
variable {b i d D M H : ℕ} {c γ N ξ X G R K β : ℝ} {k : ℤ × ℤ}

theorem depth (hb : 2 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (hγ : 0 < γ)
    (hi : 100 ≤ γ*i) (hid : i ≤ d) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) :
    ((b:ℝ)^(γ*i))^5*level b i c ≤ N := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp := zero_lt_one.trans_le h1
  rw [level,← rpow_mul_natCast hp.le,← rpow_natCast (b:ℝ) (i-splitIndex c i),
    ← rpow_add hp,Nat.cast_sub (split_le hc hc' i)]
  refine le_trans (rpow_le_rpow_of_exponent_le h1 ?_) hN
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hid)
    (by linarith only [hc',hγ] : 0 ≤ 1-c+6*γ)
  push_cast
  linarith only [hl,hi,split_upper c i]

theorem radius_lower (hb : 2 ≤ b) (hc : 100*γ < c) (hi : 100 ≤ γ*i) :
    2*((b:ℝ)^(γ*i))^7 ≤ (b:ℝ)^((splitIndex c i:ℝ)/3) := by
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ b := by linarith
  have hp := zero_lt_one.trans_le h1
  rw [← rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [mul_comm,← rpow_add_one hp.ne']
  apply rpow_le_rpow_of_exponent_le h1
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg i),hi,split_upper c i]

structure Params (G R N : ℝ) (D : ℕ) : Prop where
  hg : 16 ≤ G
  hn : 8 ≤ N
  hb : 0 < R/N
  small : G^5*(R/N) ≤ 1
  wide : 16*(D:ℝ) ≤ N

theorem params (s : Scale X G R D M) (hN : G^5*R ≤ N) : Params G R N D := by
  have hr := s.r_pos
  have hg := s.g_pos
  have hRN : R ≤ N := (le_mul_of_one_le_left hr.le (one_le_pow₀ s.one_le_g)).trans hN
  have hn := hr.trans_le hRN
  have hm : 1 ≤ (M:ℝ) := by
    exact_mod_cast (Nat.cast_pos.mp s.count_pos : 1 ≤ M)
  have hd := s.short
  rw [width,mul_one_div,div_le_iff₀ (mul_pos (by norm_num) s.count_pos)] at hd
  refine ⟨s.hg,by linarith only [s.size,hRN,hm],div_pos hr hn,?_,?_⟩
  · rw [← mul_div_assoc,div_le_one hn]
    exact hN
  · linarith only [hd,s.size,hRN,hm]

theorem record_params (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) (hid : i ≤ d)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) :
    Params ((b:ℝ)^(γ*i)) (level b i c) N (cutoff b i c γ) := by
  have h1 : 100 ≤ γ*i := by linarith only [(div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)]
  have h2 := (lt_min_iff.mp hgap).2
  have hc' : c ≤ 1 := by linarith
  exact params (record_scale hb hc.le hc' (by linarith) (by linarith))
    (depth hb hc.le hc' hγ h1 hid hN)

end Lumen.Translated
end
