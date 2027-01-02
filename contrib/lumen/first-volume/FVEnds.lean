import FCClean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

def root (B x : ℝ) := √(x/B)

structure Point (B x y : ℝ) : Prop where
  low : 1/2 ≤ root B x
  high : root B x ≤ 199/200
  square : B * (root B x)^2 = x
  cube : B * (root B x)^3 = y

theorem from_square (hp : 0 < B) (hl : B*(1/2)^2 ≤ x) (hh : x ≤ B*(199/200)^2) :
    Point B x (height (3/2) B x) := by
  have hx : 0 ≤ x := le_trans (by positivity) hl
  have he : (root B x)^2 = x/B := sq_sqrt (div_nonneg hx hp.le)
  refine ⟨?_,?_,?_,?_⟩
  · have hl' := sqrt_le_sqrt ((le_div_iff₀ hp).mpr (by rwa [mul_comm] : (1/2:ℝ)^2*B ≤ x))
    rwa [sqrt_sq (by norm_num)] at hl'
  · have hh' := sqrt_le_sqrt ((div_le_iff₀ hp).mpr (by rwa [mul_comm] : x ≤ (199/200:ℝ)^2*B))
    rwa [sqrt_sq (by norm_num)] at hh'
  · rw [he,mul_div_cancel₀ _ hp.ne']
  · rw [← square_cube (show 0 ≤ root B x from sqrt_nonneg _),he]
    rfl

theorem inverse (hp : 0 < B) (hy : 0 ≤ y) :
    height (3/2) B (height (2/3) B y) = y := by
  unfold height
  rw [mul_div_cancel_left₀ _ hp.ne',← Real.rpow_mul (div_nonneg hy hp.le),
      show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one,mul_div_cancel₀ _ hp.ne']

theorem from_cube (hp : 0 < B) (hy : 0 ≤ y) (hl : B*(1/2)^2 ≤ height (2/3) B y)
    (hh : height (2/3) B y ≤ B*(199/200)^2) : Point B (height (2/3) B y) y := by
  have h := from_square hp hl hh
  rwa [inverse hp hy] at h

end Lumen.FirstVolume
end
