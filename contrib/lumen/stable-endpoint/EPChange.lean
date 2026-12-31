import EPCarry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

def stable (b d : ℕ) (s t : ℝ) :=
  ∀ u ∈ Set.Icc t (t+(b:ℝ)^(-s)), agrees b d (t^2) (u^2) ∧ agrees b d (t^3) (u^3)

theorem powers {η : ℝ} (ht : 0 ≤ t) (hu : u ≤ 1) (h : t ≤ u) (he : u-t ≤ η) :
    (t^2 ≤ u^2 ∧ u^2-t^2 ≤ 4*η) ∧ (t^3 ≤ u^3 ∧ u^3-t^3 ≤ 4*η) := by
  have hu0 := ht.trans h
  have ht1 := h.trans hu
  have h2 : u+t ≤ 4 := by linarith
  have h3 : u^2+u*t+t^2 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ht1 hu0]
  refine ⟨⟨pow_le_pow_left₀ ht h _,?_⟩,⟨pow_le_pow_left₀ ht h _,?_⟩⟩
  · nlinarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h),he]
  · nlinarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h),he]

theorem scale (hb : 2 ≤ b) (hm : m ≤ d) (hg : γ ≤ 1) (hd : 100 ≤ γ*d)
    (hs : 2*(d:ℝ) ≤ s) :
    (b:ℝ)^(-s) ≤ 1/4 ∧
    (b:ℝ)^(d-m)*(4*(b:ℝ)^(-s)) ≤ (b:ℝ)^(-(m:ℝ)-γ*d/2) := by
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb2]
  have hp : 0 < (b:ℝ) := zero_lt_one.trans_le hb1
  have h4 : 4 ≤ (b:ℝ)^(2:ℝ) := by rw [rpow_two]; nlinarith only [hb2]
  have hgd : γ*d ≤ (d:ℝ) := by simpa using mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg d)
  constructor
  · rw [rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h4.trans
      (rpow_le_rpow_of_exponent_le hb1 (by linarith only [hs,hgd,hd])))
  calc
    _ ≤ (b:ℝ)^(d-m)*((b:ℝ)^(2:ℝ)*(b:ℝ)^(-s)) := by gcongr
    _ ≤ _ := by
      rw [← rpow_natCast,← rpow_add hp,← rpow_add hp,Nat.cast_sub hm]
      exact rpow_le_rpow_of_exponent_le hb1 (by linarith only [hs,hgd,hd])

theorem unstable (hb : 2 ≤ b) (hm : m ≤ d) (hg : γ ≤ 1) (hd : 100 ≤ γ*d)
    (hs : 2*(d:ℝ) ≤ s) (ht : 1/2 ≤ t) (ht' : t < 3/4)
    (hn : ¬ stable b d s t) :
    closeTo (b^m) ((b:ℝ)^(-(m:ℝ)-γ*d/2)) (Int.fract ((b:ℝ)^(d-m)*t^2)) ∨
    closeTo (b^m) ((b:ℝ)^(-(m:ℝ)-γ*d/2)) (Int.fract ((b:ℝ)^(d-m)*t^3)) := by
  obtain ⟨hw,he⟩ := scale hb hm hg hd hs
  unfold stable at hn
  push Not at hn
  obtain ⟨u,⟨h1,h2⟩,hn⟩ := hn
  obtain ⟨⟨hsq,hsq'⟩,⟨hcu,hcu'⟩⟩ := powers (t:=t) (u:=u) (η:=(b:ℝ)^(-s))
    (by linarith) (by linarith) h1 (by linarith)
  by_cases hx : agrees b d (t^2) (u^2)
  · exact .inr (failed_digit (by omega) hm hcu
      ((mul_le_mul_of_nonneg_left hcu' (by positivity)).trans he) (hn hx))
  · exact .inl (failed_digit (by omega) hm hsq
      ((mul_le_mul_of_nonneg_left hsq' (by positivity)).trans he) hx)

end Lumen.Endpoint
end
