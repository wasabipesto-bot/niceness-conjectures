import SSPairs

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Spectrum
open Finset Real Lumen.Fejer Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {q D : ℕ} {n : ℤ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

theorem block_pairs (D : ℕ) (x : ℝ) :
    (↑(‖block D x‖^2):ℂ) = ∑ p ∈ nodes D, wave (delta p*x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,block,map_sum,sum_mul_sum,
    nodes,sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [cross,delta]
  dsimp only
  push_cast
  rw [sub_mul]

theorem block_line (D : ℕ) (x : ℝ) :
    (↑(‖block D x‖^2):ℂ) =
      ∑ n ∈ line D, ((D-n.natAbs:ℕ):ℂ)*wave (n*x) := by
  rw [block_pairs,← sum_fiberwise_of_maps_to (delta_mem D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = ∑ _p ∈ (nodes D).filter (fun p => delta p = n), wave (n*x) := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,multiplicity]

theorem kernel_line (D : ℕ) (x : ℝ) :
    (kernel D x:ℂ) = ∑ n ∈ line D, (tent D n:ℂ)*wave (n*x) := by
  rw [kernel,Complex.ofReal_div,Complex.ofReal_natCast,block_line,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [tent,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_eq_mul_inv]
  ring

theorem complex_weight (D q j : ℕ) (x : ℝ) :
    (Smoothing.weight q D x j:ℂ) =
      (∑ n ∈ line D, (tent D n:ℂ)*wave (n*(x-(j:ℝ)/q))) / q := by
  rw [Smoothing.weight,Complex.ofReal_div,Complex.ofReal_natCast,kernel_line]

end Lumen.Spectrum
end
