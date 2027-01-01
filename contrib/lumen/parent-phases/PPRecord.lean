import PPTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentPhases
open Finset Real Lumen.KL
open scoped Classical ComplexConjugate
variable {g u v : ℝ → ℝ} {q σ x y A b B h r s t : ℝ} {n : ℕ}

theorem graph (w : Span b B h r s A n) (hq : q = 3/2 ∨ q = 2/3) :
    ‖corr (fun x => x^q) b B h r s A n‖ ≤ cost B h r s := by
  rcases hq with hq|hq
  · simpa only [one_mul] using estimate w (powers (σ:=1) (Or.inl ⟨rfl,hq⟩))
  have e : corr (fun x => -1*x^q) b B h r s A n =
      corr (fun x => x^q) b B (-h) r s A n := by
    simp only [corr,phase,neg_mul,one_mul,mul_neg]
  have hx := estimate w (powers (σ:=-1) (Or.inr ⟨rfl,hq⟩))
  rwa [e,reverse_mode] at hx

/-- Both orientations, every nonzero real mode in the short separation range. -/
theorem correlation (w : Span b B |h| r s A n) (hq : q = 3/2 ∨ q = 2/3) :
    ‖corr (fun x => x^q) b B h r s A n‖ ≤ cost B |h| r s := by
  have he := graph w hq
  rcases le_total 0 h with hp|hp
  · simpa only [abs_of_nonneg hp] using he
  rw [abs_of_nonpos hp,reverse_mode] at he
  rwa [abs_of_nonpos hp]

theorem exact_phase (hb : 0 < b) (hB : 0 < B) (q h r t : ℝ) :
    phase (fun x => x^q) b B h r t = h*(b*B)*((b*t+r)/(b*B))^q := by
  have he : coord b B r t = (b*t+r)/(b*B) := by
    rw [coord]
    field_simp
  rw [phase,he]

/-- The unlinearized pair sum from C4.38 §2.3, m=bB. -/
theorem pair (w : Span b B |h| r s A n) (hq : q = 3/2 ∨ q = 2/3) :
    let m := b*B
    ‖∑ j ∈ range n, wave (h*m*((b*(A+j)+s)/m)^q) *
      conj (wave (h*m*((b*(A+j)+r)/m)^q))‖ ≤ 10*B/(π*(|h| *(s-r))) := by
  have he := correlation w hq
  rw [corr_product] at he
  simpa only [exact_phase w.base w.scale,cost] using he

end Lumen.ParentPhases
end
