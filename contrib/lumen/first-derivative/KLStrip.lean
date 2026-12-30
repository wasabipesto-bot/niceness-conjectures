import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

/-- The displacement from one fixed integer. -/
def Inside (δ x : ℝ) := δ ≤ x ∧ x ≤ 1-δ

def q (x : ℝ) := cos (π*x) / sin (π*x)
def edge (δ : ℝ) := 1/(2*sin (π*δ))
def bound (δ : ℝ) := 2*edge δ + q δ

theorem angles (hd : 0 < δ) (hx : Inside δ x) :
    0 < π*x ∧ π*x < π := by
  have ha := hd.trans_le hx.1
  have hb : x < 1 := by linarith [hx.2]
  exact ⟨mul_pos pi_pos ha, by simpa using mul_lt_mul_of_pos_left hb pi_pos⟩

theorem sine_pos (hd : 0 < δ) (hx : Inside δ x) : 0 < sin (π*x) :=
  sin_pos_of_pos_of_lt_pi (angles hd hx).1 (angles hd hx).2

theorem reflected (x : ℝ) : q (1-x) = -q x := by
  unfold q
  rw [mul_sub,mul_one,cos_pi_sub,sin_pi_sub,neg_div]

theorem anti (hd : 0 < δ) (hx : Inside δ x) (hy : Inside δ y)
    (hxy : x ≤ y) : q y ≤ q x := by
  have h : 0 ≤ sin (π*y-π*x) := sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy pi_pos.le))
    (by linarith [(angles hd hx).1,(angles hd hy).2])
  rw [sin_sub] at h
  unfold q
  rw [div_le_div_iff₀ (sine_pos hd hy) (sine_pos hd hx)]
  linarith only [h]

theorem q_range (hd : 0 < δ) (hx : Inside δ x) :
    -q δ ≤ q x ∧ q x ≤ q δ := by
  have he := hx.1.trans hx.2
  rw [← reflected δ]
  exact ⟨anti hd hx ⟨he,le_rfl⟩ hx.2,anti hd ⟨le_rfl,he⟩ hx hx.1⟩

theorem sine_floor (hd : 0 < δ) (hx : Inside δ x) :
    sin (π*δ) ≤ sin (π*x) := by
  have ha : -(π/2) ≤ π*δ := by linarith [pi_pos, mul_pos pi_pos hd]
  rcases le_total (π*x) (π/2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two ha h (mul_le_mul_of_nonneg_left hx.1 pi_pos.le)
  · rw [← sin_pi_sub (π*x)]
    apply sin_le_sin_of_le_of_le_pi_div_two ha (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]

theorem endpoints (hd : 0 < δ) (hx : Inside δ x) :
    edge x ≤ edge δ := by
  exact one_div_le_one_div_of_le
    (mul_pos (by norm_num) (sine_pos hd (show Inside δ δ from ⟨le_rfl,hx.1.trans hx.2⟩)))
    (mul_le_mul_of_nonneg_left (sine_floor hd hx) (by norm_num))

theorem strip_self (hd' : δ ≤ 1/2) : Inside δ δ := ⟨le_rfl, by linarith⟩

theorem at_least_one (hd : 0 < δ) (hd' : δ ≤ 1/2) : 1 ≤ bound δ := by
  have hs := sine_pos hd (strip_self hd')
  have hc := (q_range hd (strip_self hd')).1
  unfold bound edge
  have hb : 1 ≤ 2*(1/(2*sin (π*δ))) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [sin_le_one (π*δ)]
  linarith only [hc,hb]

theorem bound_half (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    bound δ = q (δ/2) := by
  have h : Inside (δ/2) (δ/2) := strip_self (by linarith)
  have h₁ := sine_pos hd (strip_self hd')
  have h₂ := sine_pos (by linarith : 0 < δ/2) h
  unfold bound q edge
  rw [← mul_div_assoc π] at h₂ ⊢
  field_simp
  rw [show π*δ = 2*(π*δ/2) by ring, sin_two_mul,cos_two_mul]
  ring_nf

theorem explicit (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    bound δ ≤ 2/(π*δ) := by
  have h₀ : 0 < π*(δ/2) := by positivity
  have h₁ : π*(δ/2) < π/2 := by
    linarith [mul_lt_mul_of_pos_left (show δ/2 < 1/2 by linarith) pi_pos]
  have ht := le_tan h₀.le h₁
  rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,h₁⟩)] at ht
  rw [bound_half hd hd',q,div_le_div_iff₀
    (sin_pos_of_pos_of_lt_pi h₀ (by linarith)) (by positivity)]
  linarith only [ht]

end Lumen.KL
end
