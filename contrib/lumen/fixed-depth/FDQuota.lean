import FDTree

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FixedDepth
open Real Finset Lumen.FirstMass Lumen.FirstClean Lumen.ParentCount Lumen.CurvedUnits
open scoped Classical
variable {q : ℝ} {b j n T : ℕ} {D : Finset ℕ} {x : Node}

def quota (b j : ℕ) : ℝ := (b:ℝ)^j/(2*200^j) + (b:ℝ)^j/400^j

theorem initial (b : ℕ) : quota b 1 = (b:ℝ)/200 := by
  unfold quota
  ring

theorem balance (b j : ℕ) :
    (quota b j - (b:ℝ)^j/(2*400^j)) * ((b:ℝ)/200) = quota b (j+1) := by
  unfold quota
  rw [pow_succ,pow_succ,pow_succ]
  ring

theorem accounting {m : ℝ} (hj : j < n) (hm : quota b j ≤ m) :
    quota b (j+1) ≤ (m - (↑(b^j:ℕ):ℝ)/(2*(param n:ℝ)^2)) * ((b:ℝ)/200) := by
  rw [← balance,Nat.cast_pow]
  refine mul_le_mul_of_nonneg_right (sub_le_sub hm ?_) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (enough hj) (by norm_num))

theorem population (hb : minBase n ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ q : ℝ, power q ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Family q (b^j) j (level q b D j) ∧ quota b j ≤ (#(level q b D j):ℝ) := by
  obtain ⟨q,hq,ha,hm⟩ := start_count (first_bound hb) hd
  refine ⟨q,hq,?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [level_one,pow_one,initial]
    exact ⟨ha,hm⟩
  | succ k hk ih =>
    intro hn
    obtain ⟨f,hf⟩ := ih (by omega)
    have hkn : k < n := hn
    obtain ⟨g,hg⟩ := grow hq (step_budget hb hd hk hkn) f
    rw [level_step hk,pow_succ']
    exact ⟨g,(accounting hkn hf).trans hg⟩

end Lumen.FixedDepth
end
