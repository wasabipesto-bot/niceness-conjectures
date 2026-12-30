import SDVariation

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

variable {r : ℝ} {F g h : ℝ → ℝ}

variable {C M : ℝ}

theorem diameter (hp : 0 < μ) (hC : 1 ≤ C) (hn : ((n-1:ℕ):ℝ) ≤ M)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hu : ∀ t ∈ between r 1 n, |h t| ≤ C*μ) :
    ∀ x ∈ between r 1 n, ∀ y ∈ between r 1 n, g x - g y ≤ M*(C*μ) := by
  have hm : 0 ≤ M := (Nat.cast_nonneg _).trans hn
  have hc : 0 ≤ C := by linarith
  have part {x y : ℝ} (hx : x ∈ between r 1 n) (hy : y ∈ between r 1 n) (hxy : x < y) :
      |g y - g x| ≤ M*(C*μ) := by
    obtain ⟨t,ht,he⟩ := secant hg hx hy hxy
    rw [he,abs_mul,abs_of_pos (sub_pos.mpr hxy)]
    have h1 := hy.2
    rw [point,mul_one] at h1
    exact mul_le_mul (by linarith only [h1,hx.1,hn]) (hu t ht) (abs_nonneg _) hm
  intro x hx y hy
  rcases lt_trichotomy x y with h1 | rfl | h1
  · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact part hx hy h1)
  · rw [sub_self]
    positivity
  · exact (le_abs_self _).trans (part hy hx h1)

theorem small_span (hp : 0 < μ) (hu : μ ≤ 1/4)
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hl : ∀ t ∈ between r 1 n, μ ≤ |h t|)
    (hV : ∀ x ∈ between r 1 n, ∀ y ∈ between r 1 n, g x - g y ≤ 1) :
    ‖∑ j ∈ range n, wave (F (point r 1 j))‖ ≤ 13/√μ := by
  have hd := Real.sqrt_pos_of_pos hp
  have hd' : √μ ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine (variation hp hu zero_le_one hc hF hg hl hV).trans ?_
  field_simp
  linarith

theorem second_derivative (hp : 0 < μ) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hn : ((n-1:ℕ):ℝ) ≤ M)
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hl : ∀ t ∈ between r 1 n, μ ≤ |h t|)
    (hu : ∀ t ∈ between r 1 n, |h t| ≤ C*μ) :
    ‖∑ j ∈ range n, wave (F (point r 1 j))‖ ≤ 4*C*M*√μ + 9/√μ := by
  have hd := Real.sqrt_pos_of_pos hp
  have hm : 0 ≤ M := by linarith
  have hcp : 0 ≤ C := by linarith
  by_cases hμ : μ ≤ 1/4
  · have hd' : √μ ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    refine (variation hp hμ (by positivity) hc hF hg hl
      (diameter hp hC hn hg hu)).trans ?_
    field_simp
    linarith only [hd',congrArg (fun x => C*M*x) (Real.sq_sqrt hp.le)]
  · have hd' : 1/2 ≤ √μ := by
      by_contra! H
      exact hμ ((Real.sqrt_le_iff.mp H.le).2.trans (by norm_num))
    have hn' : (n:ℝ) ≤ ((n-1:ℕ):ℝ)+1 := by
      exact_mod_cast (show n ≤ n-1+1 by omega)
    have hc' : M ≤ C*M := le_mul_of_one_le_left hm hC
    refine (simple (range n) (fun j => F (point r 1 j))).trans ?_
    rw [card_range]
    linarith only [hn',hn,hM,hc',mul_le_mul_of_nonneg_left hd' (mul_nonneg hcp hm),
      show 0 ≤ 9/√μ by positivity]

end Lumen.Second
end
