import GSFloor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridSize
open Real
variable {p Q b s : ℕ} {δ α ε N : ℝ}

def minimum (δ α : ℝ) := max (depth δ) ⌈(8:ℝ)/α⌉₊

/-- C4.41 §5(3), including both losses in (8) with coefficient α/8. -/
theorem sizes (hb : b = p*Q) (hb' : b = 10*s) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) (hα : 0 < α) (hs : minimum δ α ≤ s) :
    let c := cut δ
    let γ := rate δ
    let N := grid b p s
    let L := rows α N s
    0 < c ∧ 0 < γ ∧ 100*γ < min c (1-4*c) ∧
    ⌈(100:ℝ)/γ⌉₊ ≤ s ∧
    (b:ℝ)^((1-c+6*γ)*s) ≤ N ∧ 5 ≤ N ∧ 8*4^s ≤ α*N ∧
    0 < L ∧ α*N/(16*4^s) ≤ (L:ℝ) := by
  obtain ⟨ht,ha⟩ := max_le_iff.mp hs
  have h64 := (depth_cost hδ ht).2
  obtain ⟨hc,hγ,hgap,_⟩ := params hδ
  obtain ⟨hle,hg⟩ := scales hb hb' hδ hq ht
  have hn := large (by omega) (gap_bounds hδ).1 hg
  have h5 : (5:ℝ) ≤ grid b p s := by
    have h8 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show 1 ≤ s by omega)
    exact le_trans (by norm_num) (h8.trans hn)
  have hpay := payment ha hα hn
  exact ⟨hc,hγ,hgap,ht,hle.trans hg,h5,hpay,floor_bound hpay⟩

end Lumen.GridSize
end
