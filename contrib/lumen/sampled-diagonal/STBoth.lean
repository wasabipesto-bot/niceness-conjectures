import STCell

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

def atCurve (H : ℕ) (R β : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) :=
  powerTest H β F t (torus (curve R t))

def atMean (D H : ℕ) (β : ℝ) (a : Freq → ℂ) (t : ℝ) : ℂ := ↑(diagonal D H β t a)

theorem on_curve (g : Grid M R N w) (hH : 0 < H) (hs : Small F) (hf : Regular D F)
    (β ξ : ℝ) :
    ‖empirical N ξ (atCurve H R β F) -
      observed R N ξ w (fun j => powerTest H β F (start w j))‖ ≤ cost D H β w :=
  compare_tags g ξ (fun t u => powerTest H β F u (torus (curve R t)))
    (by have := g.hw; unfold cost; positivity)
    (fun _ ht _ hu hw => power_change hH hs hf ht hu hw _ _)

theorem off_curve (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) (β ξ : ℝ) :
    ‖target M N ξ w (fun j => (diagonal D H β (start w j) a:ℂ)) -
      empirical N ξ (atMean D H β a)‖ ≤ cost D H β w := by
  rw [norm_sub_rev,target_tags g ξ (fun t => (diagonal D H β t a:ℂ))]
  exact compare_tags g ξ (fun _ => atMean D H β a)
    (by have := g.hw; unfold cost; positivity)
    (fun _ ht _ hu hw => diagonal_change hH hs hf ht hu hw β)

theorem both (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) {δ : ℝ}
    (he : ‖observed R N ξ w (fun j => powerTest H β (poly D a) (start w j)) -
      target M N ξ w (fun j => (diagonal D H β (start w j) a:ℂ))‖ ≤ δ) :
    ‖empirical N ξ (atCurve H R β (poly D a)) - empirical N ξ (atMean D H β a)‖ ≤
      2*cost D H β w + δ := by
  have merge (x y z v : ℂ) (r : ℝ) (hx : ‖x-y‖ ≤ r) (hy : ‖y-z‖ ≤ δ) (hz : ‖z-v‖ ≤ r) :
      ‖x-v‖ ≤ 2*r+δ := by
    rw [show x-v = (x-y)+(y-z)+(z-v) by ring]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hx hy)) hz).trans_eq (by ring))
  exact merge _ _ _ _ _ (on_curve g hH hs hf β ξ) he (off_curve g hH hs hf β ξ)

end Lumen.Sampled
end
