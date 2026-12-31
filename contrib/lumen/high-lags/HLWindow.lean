import HLShape

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

abbrev W (N ξ : ℝ) := window ξ N (1/2) (1/4)

theorem length (hn : 8 ≤ N) (ξ : ℝ) : N ≤ 8*(#(W N ξ):ℝ) ∧ 0 < (#(W N ξ):ℝ) := by
  have h := (abs_lt.mp (window_card (by linarith : 0 < N)
    (by norm_num : (0:ℝ) < 1/4) ξ (1/2))).1
  unfold W
  constructor <;> linarith

theorem reindex (hn : 8 ≤ N) (ξ T : ℝ) (u v : ℤ) :
    ∃ l : ℤ, (∀ x ∈ between l 1 #(W N ξ), grid ξ N x ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ j ∈ W N ξ, wave (speed T u v (sample ξ N j))) =
      ∑ j ∈ range #(W N ξ), wave (signal T N ξ u v (point l 1 j)) := by
  let l : ℤ := ⌈N*(1/2)-ξ⌉
  let r : ℤ := ⌈N*(1/2+1/4)-ξ⌉
  have hp : 0 < N := by linarith
  have hc : #(W N ξ) = (r-l).toNat := Int.card_Ico _ _
  have hh : 0 < #(W N ξ) := Nat.cast_pos.mp (length hn ξ).2
  have mem (j : ℤ) : j ∈ W N ξ ↔ l ≤ j ∧ j < r := mem_Ico
  refine ⟨l,?_,?_⟩
  · intro x hx
    have h1 := ((mem_window hp).mp ((mem l).mpr ⟨le_rfl,by omega⟩)).1
    have h2 := ((mem_window hp).mp ((mem (l+↑(#(W N ξ)-1:ℕ))).mpr
      ⟨by omega,by omega⟩)).2
    unfold sample at h1 h2
    push_cast only [Int.cast_add,Int.cast_natCast] at h2
    have h3 := hx.2
    rw [point,mul_one] at h3
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    rw [grid,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [h1,h2,h3,hx.1,hp]
  · refine sum_bij' (fun j _ => (j-l).toNat) (fun i _ => l+i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem] at hj
      rw [mem_range]
      omega
    · intro i hi
      rw [mem_range] at hi
      rw [mem]
      omega
    · intro j hj
      rw [mem] at hj
      omega
    · intro i _
      omega
    · intro j hj
      rw [mem] at hj
      rw [signal,grid,point,mul_one,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),
        Int.cast_sub,show (l:ℝ)+(j-l) = j by ring]
      rfl

end Lumen.HighLag
end
