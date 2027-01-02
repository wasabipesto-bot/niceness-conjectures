import CUPiece

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

structure Band (q u v : ℝ) : Prop where
  exponent : power q
  lo : 1/8 ≤ u
  hi : v ≤ 1
  gap : 1/10 ≤ v-u
  first : 2/3 ≤ Lumen.CurvedUnits.slope q u ∧ Lumen.CurvedUnits.slope q u ≤ 1
  last : 2/3 ≤ Lumen.CurvedUnits.slope q v ∧ Lumen.CurvedUnits.slope q v ≤ 1

theorem square_cube (hx : 0 ≤ x) : (x^2)^(3/2:ℝ) = x^3 := by
  rw [← Real.rpow_natCast_mul hx 2,show (↑(2:ℕ):ℝ)*(3/2) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast]

theorem cube_square (hx : 0 ≤ x) : (x^3)^(2/3:ℝ) = x^2 := by
  rw [← Real.rpow_natCast_mul hx 3,show (↑(3:ℕ):ℝ)*(2/3) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast]

theorem sq_slope (hx : 0 < x) : Lumen.CurvedUnits.slope (3/2) (x^2) = 3*x/2 := by
  rw [Lumen.CurvedUnits.slope,Real.rpow_sub_one (by positivity),square_cube hx.le]
  field_simp

theorem cb_slope (hx : 0 < x) : Lumen.CurvedUnits.slope (2/3) (x^3) = 2/(3*x) := by
  rw [Lumen.CurvedUnits.slope,Real.rpow_sub_one (by positivity),cube_square hx.le]
  field_simp

theorem squares : Band (3/2) ((1/2)^2) ((2/3)^2) := by
  refine ⟨Or.inl rfl,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · rw [sq_slope (by norm_num)]
    norm_num
  rw [sq_slope (by norm_num)]
  norm_num

theorem cubes : Band (2/3) ((2/3)^3) ((199/200)^3) := by
  refine ⟨Or.inr rfl,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · rw [cb_slope (by norm_num)]
    norm_num
  rw [cb_slope (by norm_num)]
  norm_num

end Lumen.FirstMass
end
