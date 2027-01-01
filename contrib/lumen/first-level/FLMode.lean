import FLBend
import FLScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstLevel
open Finset Real Lumen.KL Lumen.ParentPhases Lumen.PhaseIntervals
open scoped Classical ComplexConjugate
variable {q A b h σ t l : ℝ} {n T : ℕ}

theorem single (z : Window A b n) (hq : q = 3/2 ∨ q = 2/3)
    (ht : 0 < T) (hl : 1 ≤ |h|) (hu : |h| ≤ (T:ℝ)^2) :
    ‖∑ j ∈ range n, wave (h*sample q A b j)‖ ≤ 350*T*√b := by
  have hh := zero_lt_one.trans_le hl
  have hb := zero_lt_one.trans_le z.size
  have he := control hb ht hl hu
  rcases hq with hq|hq
  · have hx := curved_mode z (powers (σ:=1) (Or.inl ⟨rfl,hq⟩)) hh
    simpa only [sample,Lumen.ParentPhases.phase,coord,point,mul_one,one_mul,zero_div,add_zero,mul_assoc] using
      hx.trans he
  have hx := curved_mode (h:=-h) z (powers (σ:=-1) (Or.inr ⟨rfl,hq⟩))
    (by rwa [abs_neg])
  rw [abs_neg] at hx
  simpa only [sample,Lumen.ParentPhases.phase,coord,point,mul_one,one_mul,zero_div,add_zero,neg_mul,mul_neg,
    neg_neg,mul_assoc] using hx.trans he

theorem combined (z : Window A b n) (hq : q = 3/2 ∨ q = 2/3) (ht : 0 < T) :
    remainder (T^2) (range n) (fun _ => 1) (sample q A b) ≤
      (2*(T:ℝ)^2)*(350*T*√b) := by
  have hf (k : ℤ) (hk : k ∈ modes (T^2)) :
      ‖fourier (range n) (fun _ => 1) (sample q A b) k‖ ≤ 350*T*√b := by
    obtain ⟨hl,hu⟩ := mode_bound hk
    rw [Nat.cast_pow] at hu
    simpa only [fourier,Complex.ofReal_one,one_mul] using single z hq ht hl hu
  refine (sum_le_sum hf).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mode_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

end Lumen.FirstLevel
end
