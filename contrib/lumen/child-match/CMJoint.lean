import CMCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {P Q b i j r u v : ℕ} {D : Finset ℕ}

/-- Outside the two exceptional sets, any covered long cut with a common reference
point has many child indices avoiding the prescribed set in both coordinates. -/
theorem matched {n N T : ℕ} (D : Finset ℕ) (hp : q*p = 1)
    (hP : Row q P B b) (hf : (P:ℝ)+n ≤ B) (hQ : Row p Q B b) (hs : (Q:ℝ)+N ≤ B)
    (ht : 60000 ≤ T) (hb : (32*T^4)^5 ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ E ⊆ range n, ∃ F ⊆ range N, 2*(T:ℝ)^2*((#E:ℝ)+#F) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ k ∈ range N, k ∉ F →
      ∀ u v : ℕ, u ≤ v → Cover q B b (P+j) (Q+k) u v →
      ∀ z ∈ segment (P+j : ℕ) B, z^q ∈ segment (Q+k : ℕ) B →
      ∀ a ∈ Set.Icc (2/3:ℝ) 1, Lumen.CurvedUnits.slope q z = a →
      (b:ℝ)*depth a - 2 ≤ (v:ℝ)-u →
      6/1000*(b:ℝ) ≤ (#(both q B b (P+j) (Q+k) D u v):ℝ) := by
  obtain ⟨E,hE,F,hF,hc,h⟩ := joint D hP hf hQ hs ht hb hd
  refine ⟨E,hE,F,hF,hc,?_⟩
  intro j hj hE' k hk hF' u v hu c z hz hy a ha he hlen
  have h0 := Lumen.ParentPhases.pos (within c.row hz)
  have hi : Lumen.CurvedUnits.slope p (z^q) = 1/a := by
    rw [← he,← reciprocal hp h0,one_div_one_div]
  have he' := h j hj hE' k hk hF' u v hu c.last
  rw [← Nat.cast_add,← Nat.cast_add] at he'
  exact (he' c.slopes 0 b (Nat.zero_le _) le_rfl z hz (z^q) hy a ha he hi hlen).trans
    (count c hp D)

end Lumen.ChildMatch
end
