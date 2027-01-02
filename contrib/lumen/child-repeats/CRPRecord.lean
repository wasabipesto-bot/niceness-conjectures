import CRPFresh

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D : Finset ℕ}

theorem survivors {n N T : ℕ} (D : Finset ℕ) (hp : q*p = 1)
    (hP : Row q P B b) (hf : (P:ℝ)+n ≤ B) (hQ : Row p Q B b) (hs : (Q:ℝ)+N ≤ B)
    (ht : 60000 ≤ T) (hb : (32*T^4)^5 ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ E ⊆ range n, ∃ F ⊆ range N, 2*(T:ℝ)^2*((#E:ℝ)+#F) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ k ∈ range N, k ∉ F →
      ∀ u v : ℕ, u ≤ v → Cover q B b (P+j) (Q+k) u v →
      ∀ z ∈ segment (P+j : ℕ) B, z^q ∈ segment (Q+k : ℕ) B →
      ∀ a ∈ Set.Icc (2/3:ℝ) 1, Lumen.CurvedUnits.slope q z = a →
      (b:ℝ)*depth a - 2 ≤ (v:ℝ)-u →
      ∀ K : ℕ, 0 < K → (K:ℝ)*(a+16/B) ≤ K-1 →
      ∀ H : Finset ℕ, 1000*(K+2*#H) ≤ b →
      5/1000*(b:ℝ) ≤ (#(fresh q B b (P+j) (Q+k) D H u v):ℝ) := by
  obtain ⟨E,hE,F,hF,hc,h⟩ := matched D hp hP hf hQ hs ht hb hd
  refine ⟨E,hE,F,hF,hc,?_⟩
  intro j hj hj' k hk hk' u v hu c z hz hy a ha he hlen K hK hsl H hh
  exact local_count c (away_of_anchor c hz he hsl) hK H hh
    (h j hj hj' k hk hk' u v hu c z hz hy a ha he hlen)

end Lumen.ChildRepeats
end
