import FAMargin

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

/-- No matching of children is assumed here. Compare the two counts numerically. -/
theorem joint {C p : ℝ} {N : ℕ} (D : Finset ℕ)
    (fast : Row q A B b) (hf : A+n ≤ B) (slow : Row p C B b) (hs : C+N ≤ B)
    (ht : 60000 ≤ T) (hb : (32*T^4)^5 ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ E ⊆ range n, ∃ F ⊆ range N, 2*(T:ℝ)^2*((#E:ℝ)+#F) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ k ∈ range N, k ∉ F →
      ∀ u v : ℕ, u ≤ v → v ≤ b → Block q (A+j) B b u v →
      ∀ l r : ℕ, l ≤ r → r ≤ b →
      ∀ z ∈ segment (A+j) B, ∀ y ∈ segment (C+k) B, ∀ a ∈ Set.Icc (2/3:ℝ) 1,
      Lumen.CurvedUnits.slope q z = a → Lumen.CurvedUnits.slope p y = 1/a →
      (b:ℝ)*depth a - 2 ≤ (v:ℝ)-u →
      6/1000*(b:ℝ) ≤ (#(kept q (A+j) B b D u v):ℝ) - #(bad p (C+k) B b D l r) := by
  have ht' : 0 < T := by omega
  obtain ⟨E,hE,hc,he⟩ := allowed_lower D fast hf ht' hb
  obtain ⟨F,hF,hc',he'⟩ := forbidden D slow hs ht' hb
  refine ⟨E,hE,F,hF,?_,?_⟩
  · linarith only [hc,hc']
  intro j hj hj' k hk hk' u v hu hv hblock l r hl hr z hz y hy a ha h1 h2 hu'
  exact surplus ht hb ha hu' hd
    (he j hj hj' u v hu hv hblock z hz a ha h1)
    (he' k hk hk' l r hl hr y hy a ha h2)

end Lumen.FastChildren
end
