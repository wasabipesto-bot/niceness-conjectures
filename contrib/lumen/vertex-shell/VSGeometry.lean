import FJVertex

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

def center (u v : ℤ) := -(u:ℝ)/(3*v)

def Resonant (K : ℕ) (R β : ℝ) (u v : ℤ) :=
  (K:ℤ) ≤ max |u| |v| ∧ max |u| |v| < 2*(K:ℤ) ∧ v ≠ 0 ∧
  1/4 ≤ center u v ∧ center u v ≤ 1 ∧
  Near (2*min β (1/R)) (vertex β v u)

theorem bounds (h : Resonant K R β u v) :
    |u| ≤ ((2*K:ℕ):ℤ) ∧ |v| ≤ ((2*K:ℕ):ℤ) := by
  push_cast
  exact max_le_iff.mp h.2.1.le

theorem denominator (h : Resonant K R β u v) :
    v ≠ 0 ∧ (K:ℝ) ≤ 3*|(v:ℝ)| ∧ |(v:ℝ)| ≤ 2*K := by
  obtain ⟨hl,hu,hv,hc,hd,_⟩ := h
  have he : center u v * (3*v:ℝ) = -(u:ℝ) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hv))
  have ha : |(u:ℝ)| ≤ 3*|(v:ℝ)| := by
    have h1 := congrArg abs he
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_nonneg (by linarith only [hc] : 0 ≤ center u v)] at h1
    rw [← h1]
    exact mul_le_of_le_one_left (by positivity) hd
  have h2 : (K:ℤ) ≤ 3*|v| := by
    have h3 : |u| ≤ 3*|v| := by exact_mod_cast ha
    exact hl.trans (max_le h3 (by have := abs_nonneg v; omega))
  have h4 := (max_le_iff.mp hu.le).2
  exact ⟨hv,by exact_mod_cast h2,by exact_mod_cast h4⟩

theorem phase_size (hb : 0 < β) (h : Resonant K R β u v) :
    |vertex β v u| ≤ 2*β*K := by
  have hc := h.2.2.2.1
  have hd := h.2.2.2.2.1
  have hu : |(u:ℝ)| ≤ 2*K := by exact_mod_cast (max_le_iff.mp h.2.1.le).1
  have he : vertex β v u = -(β*u)*center u v := by
    unfold vertex center
    ring
  rw [he,abs_mul,abs_neg,abs_mul,abs_of_pos hb,
    abs_of_nonneg (by linarith only [hc] : 0 ≤ center u v)]
  refine (mul_le_of_le_one_right (by positivity) hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu hb.le]

/-- The sum of the two vertex locations controls the signed difference.
It has the same positive lower bound for either sign of v. -/
theorem spacing {w : ℤ} (hb : 0 < β) (hu : Resonant K R β u v)
    (hw : Resonant K R β w v) (huw : u ≤ w) :
    β*((w:ℝ)-u)*(1/2) ≤ vertex β v u - vertex β v w := by
  have he : vertex β v u - vertex β v w =
      β*((w:ℝ)-u)*(center u v + center w v) := by
    unfold vertex center
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hu.2.2.2.1, hw.2.2.2.1])
    (mul_nonneg hb.le (sub_nonneg.mpr (Int.cast_le.mpr huw)))

end Lumen.Shell
end
