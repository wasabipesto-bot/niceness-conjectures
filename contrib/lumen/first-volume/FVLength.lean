import FVInterval

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

theorem length_bound (hb : 10000 ≤ B) (hi : e ∈ pool B) :
    1/(4*B) < root B (sq B e).hi - root B (sq B e).lo := by
  have hp : 0 < B := by linarith
  obtain ⟨l,r⟩ := points hb hi
  have h := (good hb hi).square
  let L := root B (sq B e).lo
  let R := root B (sq B e).hi
  have diff : 1/2 < B * (R-L)*(R+L) := by
    rw [mul_assoc,mul_comm (R-L),← sq_sub_sq,mul_sub]
    change 1/2 < B * root B (sq B e).hi ^ 2 - B * root B (sq B e).lo ^ 2
    rw [r.square,l.square]
    linarith only [h.wide]
  have he : L ≤ R := sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by linarith only [h.wide]) hp.le)
  have ht : R+L ≤ 2 := by unfold R L; linarith only [l.high,r.high]
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (sub_nonneg.mpr he))
  change 1/(4*B) < R-L
  rw [div_lt_iff₀ (by positivity)]
  linarith only [diff,hh]

theorem disjoint (hb : 10000 ≤ B) (hi : e ∈ pool B) (hj : f ∈ pool B) (he : e ≠ f) :
    Disjoint (interval B e) (interval B f) := by
  apply Set.disjoint_left.mpr
  intro t ht ht'
  have h := constant_digit (good hb hi).square (trace_pair hb hi ht).2.1
  have h' := constant_digit (good hb hj).square (trace_pair hb hj ht').2.1
  exact (separate hb hi hj he).1 (h.symm.trans h')

end Lumen.FirstVolume
end
