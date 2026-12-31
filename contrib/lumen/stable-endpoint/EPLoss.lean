import EPGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

def chance (N ξ : ℝ) (A : ℝ → Prop) :=
  let W := window ξ N (1/2) (1/4)
  (#(W.filter (fun j => A (sample ξ N j))):ℝ) / #W

theorem restrict_event (W : Finset ℤ) (P Q : ℤ → Prop) (U V : Finset ℤ)
    (hu : ∀ j, j ∈ U ↔ j ∈ W ∧ P j ∧ Q j)
    (hv : ∀ j, j ∈ V ↔ j ∈ W ∧ ¬ Q j) :
    |(#(W.filter P):ℝ) - (#U:ℝ)| ≤ (#V:ℝ) := by
  have eu : U = W.filter (fun j => P j ∧ Q j) := by ext j; rw [hu,mem_filter]
  have ev : V = W.filter (fun j => ¬ Q j) := by ext j; rw [hv,mem_filter]
  rw [eu,ev]
  have h := card_filter_add_card_filter_not (s:=W.filter P) Q
  have hs : ((W.filter P).filter (fun j => ¬ Q j)) ⊆ W.filter (fun j => ¬ Q j) :=
    filter_subset_filter _ (filter_subset _ _)
  have hle := card_le_card hs
  simp only [filter_filter] at h
  rw [filter_filter] at hle
  have he : (#(W.filter (fun j => P j ∧ Q j)):ℝ) +
      #(W.filter (fun j => P j ∧ ¬ Q j)) = #(W.filter P) := by exact_mod_cast h
  rw [← he,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr hle

theorem event_loss (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : 2*(d:ℝ) ≤ s) (ξ : ℝ) (A : ℝ → Prop) :
    |chance N ξ A - chance N ξ (fun t => A t ∧ stable b d s t)| ≤
      9*π^2 * (b:ℝ)^(-(γ*d/2)) := by
  refine le_trans ?_ (failure_prob hb hc hγ hgap hd hdb hN hs ξ)
  unfold chance
  dsimp only
  have h (n : ℕ) : |(n:ℝ)| = (n:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div,abs_div,h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold failures
  refine restrict_event (window ξ N (1/2) (1/4)) (fun j => A (sample ξ N j))
    (fun j => stable b d s (sample ξ N j)) _ _ ?_ ?_
  · intro j; simp only [mem_filter]
  · intro j; simp only [mem_filter]

end Lumen.Endpoint
end
