import CUPiece

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

def total (q b A : ℝ) (n : ℕ) := ∑ i ∈ range n, indicator q b A i

variable (p : Piece q b A n)
include p

theorem increment (hb : 0 < b) (hi : i ∈ range n) :
    height q b (A+(↑(i+1):ℝ)) - height q b (A+i) ≤ slopes q b A i + 16/b := by
  have he := (abs_le.mp ((model (subunit p hb hi)).affine 1 end_mem)).2
  simp only [graph,speed,mul_one,add_zero] at he
  rw [slopes,Nat.cast_add,Nat.cast_one,← add_assoc]
  linarith only [he]

theorem telescope (hb : 0 < b) :
    height q b (A+n) - height q b A ≤ (∑ i ∈ range n, slopes q b A i) + 16 := by
  have h := sum_le_sum fun i hi => increment p hb (i:=i) hi
  rw [sum_range_sub (fun j => height q b (A+j)),Nat.cast_zero,add_zero,
      sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  have hn : (n:ℝ) ≤ b := by linarith only [p.low,p.high,hb]
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 16/b)).trans_eq
    (by field_simp)

theorem piece_lower (hk : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    2/5*(n:ℝ) + 19/50*(height q b (A+n)-height q b A) - (50*b/K+71) ≤
      total q b A n := by
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have he := (abs_le.mp (Lumen.CurvedUnits.count p hk hb)).1
  simp only [rate,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at he
  unfold total
  linarith only [he,telescope p hp]

end Lumen.FirstMass
end
