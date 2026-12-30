import KLDiscrete

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

variable {r h : ℝ} {F g : ℝ → ℝ} {a : ℤ}

/-- Arithmetic progression starting at r with spacing h. -/
def point (r h : ℝ) (j : ℕ) := r + j*h

def between (r h : ℝ) (n : ℕ) := Set.Ioo r (point r h (n-1))

theorem gap (r h : ℝ) (j : ℕ) : point r h (j+1) - point r h j = h := by
  unfold point
  push_cast
  ring

theorem sample_slope (hh : 0 < h)
    (hc : ContinuousOn F (Set.Icc r (point r h (n-1))))
    (hg : ∀ t ∈ between r h n, HasDerivAt F (g t) t)
    (j : ℕ) (hj : j+1 < n) :
    ∃ t ∈ Set.Ioo (point r h j) (point r h (j+1)), t ∈ between r h n ∧
      F (point r h (j+1)) - F (point r h j) = h*g t := by
  have hl : r ≤ point r h j := le_add_of_nonneg_right (by positivity)
  have hu : point r h (j+1) ≤ point r h (n-1) := by
    unfold point
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show j+1 ≤ n-1 by omega)) hh.le) _
  have hx : point r h j < point r h (j+1) := sub_pos.mp (by rw [gap]; exact hh)
  have hs : Set.Ioo (point r h j) (point r h (j+1)) ⊆ between r h n :=
    Set.Ioo_subset_Ioo hl hu
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F g hx
    (hc.mono (Set.Icc_subset_Icc hl hu)) (fun u hu => hg u (hs hu))
  rw [gap] at he
  exact ⟨t,ht,hs ht,by rw [he,mul_div_cancel₀ _ hh.ne']⟩

theorem first_derivative (hd : 0 < δ) (hd' : δ ≤ 1/2) (hh : 0 < h)
    (hc : ContinuousOn F (Set.Icc r (point r h (n-1))))
    (hg : ∀ t ∈ between r h n, HasDerivAt F (g t) t)
    (hf : ∀ t ∈ between r h n, (a:ℝ)+δ ≤ h*g t ∧ h*g t ≤ a+1-δ)
    (ho : MonotoneOn g (between r h n) ∨ AntitoneOn g (between r h n)) :
    ‖∑ j ∈ range n, wave (F (point r h j))‖ ≤ q (δ/2) ∧ q (δ/2) ≤ 2/(π*δ) := by
  apply first_difference (a:=a) (f:=fun j => F (point r h j)) hd hd'
  · intro j hj
    obtain ⟨t,_,ht,he⟩ := sample_slope hh hc hg j hj
    rw [he]
    exact hf t ht
  · have pairwise_step (j : ℕ) (hj : j+2 < n) :
        ∃ t ∈ between r h n, ∃ u ∈ between r h n, t ≤ u ∧
          F (point r h (j+1)) - F (point r h j) = h*g t ∧
          F (point r h (j+2)) - F (point r h (j+1)) = h*g u := by
      obtain ⟨t,ht,ht',he⟩ := sample_slope hh hc hg j (by omega)
      obtain ⟨u,hu,hu',he'⟩ := sample_slope hh hc hg (j+1) hj
      exact ⟨t,ht',u,hu',(ht.2.trans hu.1).le,he,he'⟩
    rcases ho with hm | hm
    · left
      intro j hj
      obtain ⟨t,ht,u,hu,h,he,he'⟩ := pairwise_step j hj
      rw [he,he']
      exact mul_le_mul_of_nonneg_left (hm ht hu h) hh.le
    · right
      intro j hj
      obtain ⟨t,ht,u,hu,h,he,he'⟩ := pairwise_step j hj
      rw [he,he']
      exact mul_le_mul_of_nonneg_left (hm ht hu h) hh.le

end Lumen.KL
end
