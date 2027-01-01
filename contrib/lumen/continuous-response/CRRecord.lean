import CRRate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousResponse
open Finset Real MeasureTheory Lumen.NearVertex Lumen.HighLag Lumen.Translate
open scoped BigOperators Classical
variable {n H : ℕ} {N ξ β K a : ℝ} {k : ℤ × ℤ} {f : ℝ → ℝ}

open Lumen.Translated Lumen.Saving Lumen.ShellEnergy Lumen.Parent
variable {b i d : ℕ} {c γ : ℝ}

theorem radius_gap (hb : 2 ≤ b) (hc : 100*γ < c) (hi : 100 ≤ γ*i) :
    2*((b:ℝ)^(γ*i))^14 ≤ (b:ℝ)^((splitIndex c i:ℝ)/3) := by
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ b := by linarith
  have hp := zero_lt_one.trans_le h1
  rw [← rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [mul_comm,← rpow_add_one hp.ne']
  apply rpow_le_rpow_of_exponent_le h1
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg i),hi,split_upper c i]

/-- Uniform for all frequencies outside the low box, even beyond the polynomial cutoff. -/
theorem high (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) (hid : i ≤ d)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hk : k ∉ box (radius b (splitIndex c i)+1)) :
    let β := level b i c / N
    let G := (b:ℝ)^(γ*i)
    continuousPower (steps G β) β k ≤ 3*(b:ℝ)^(-4*γ*i) := by
  have p := record_params hb hc hγ hgap hi hid hN
  rw [mem_radius,not_le] at hk
  have h1 : 100 ≤ γ*i := by linarith only [(div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)]
  have he : max |(k.1:ℝ)| |(k.2:ℝ)| = (height k:ℝ) := by
    unfold height
    push_cast
    rfl
  have h2 := (radius_gap hb (lt_min_iff.mp hgap).1 h1).trans hk.le
  rw [← he] at h2
  have ht := rate p.hg p.hb p.small h2
  have hp := Nat.cast_nonneg (α:=ℝ) b
  rw [div_eq_mul_inv (3:ℝ),← rpow_mul_natCast hp,← rpow_neg hp,
    show -(γ*(i:ℝ)*↑(4:ℕ)) = -4*γ*i by push_cast; ring] at ht
  exact ht

end Lumen.ContinuousResponse
end
