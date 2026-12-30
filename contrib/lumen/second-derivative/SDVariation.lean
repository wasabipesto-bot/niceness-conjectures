import SDMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

variable {r : ℝ} {F g h : ℝ → ℝ}

theorem derivative_gaps (hp : 0 < μ)
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hl : ∀ t ∈ between r 1 n, μ ≤ |h t|) :
    Gaps (n-1) μ (inc fun j => F (point r 1 j)) := by
  let d := inc fun j => F (point r 1 j)
  have step (j : ℕ) (hj : j+1 < n-1) :
      ∃ t ∈ between r 1 n, d (j+1)-d j = h t := by
    have hx : r ≤ point r 1 j := le_add_of_nonneg_right (by positivity)
    have he (k : ℕ) : point r 1 (k+1) = point r 1 k + 1 := by
      linarith only [gap r 1 k]
    have hy : point r 1 j + 1 + 1 ≤ point r 1 (n-1) := by
      rw [← he,← he]
      unfold point
      simp only [mul_one,add_le_add_iff_left,Nat.cast_le]
      omega
    simp only [d,inc,he]
    exact step_value hx hy hc hF hg
  rcases fixed_sign hp hg hl with h1 | h1
  · left
    intro j hj
    obtain ⟨t,ht,he⟩ := step j hj
    exact (h1 t ht).trans he.ge
  · right
    intro j hj
    obtain ⟨t,ht,he⟩ := step j hj
    change μ ≤ d j - d (j+1)
    linarith only [he,h1 t ht]

theorem derivative_span
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hV : ∀ x ∈ between r 1 n, ∀ y ∈ between r 1 n, g x - g y ≤ V) :
    Span (n-1) V (inc fun j => F (point r 1 j)) := by
  intro i hi j hj
  obtain ⟨x,_,hx,hx'⟩ := sample_slope (by norm_num) hc hF i (by omega)
  obtain ⟨y,_,hy,hy'⟩ := sample_slope (by norm_num) hc hF j (by omega)
  unfold inc
  rw [hx',hy',one_mul,one_mul]
  exact hV x hx y hy

theorem variation (hp : 0 < μ) (hu : μ ≤ 1/4) (hv : 0 ≤ V)
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hl : ∀ t ∈ between r 1 n, μ ≤ |h t|)
    (hV : ∀ x ∈ between r 1 n, ∀ y ∈ between r 1 n, g x - g y ≤ V) :
    ‖∑ j ∈ range n, wave (F (point r 1 j))‖ ≤ 1+(V+2)*(4/√μ) :=
  discrete hp hu hv (derivative_gaps hp hc hF hg hl) (derivative_span hc hF hV)

end Lumen.Second
end
