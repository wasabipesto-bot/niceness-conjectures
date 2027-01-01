import PPMotion

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentPhases
open Finset Real Lumen.KL
open scoped Classical ComplexConjugate
variable {g u v : ℝ → ℝ} {q σ x y A b B h r s t : ℝ} {n : ℕ}

structure Span (b B h r s A : ℝ) (n : ℕ) : Prop where
  base : 0 < b
  scale : 0 < B
  mode : 0 < h
  left : 0 ≤ r
  right : s ≤ b
  ordered : r < s
  short : 32*h*(s-r) ≤ B
  lo : B/8 ≤ A
  hi : A + n ≤ B

def sep (B h r s : ℝ) := h*(s-r)/B

namespace Span
variable (w : Span b B h r s A n)
include w

theorem sep_bounds : 0 < sep B h r s ∧ sep B h r s ≤ 1/32 := by
  rw [sep,div_le_iff₀ w.scale]
  exact ⟨div_pos (mul_pos w.mode (sub_pos.mpr w.ordered)) w.scale,by linarith only [w.short]⟩

theorem inside (hn : 0 < n) (ht : t ∈ Set.Icc A (point A 1 (n-1))) :
    coord b B r t ∈ domain ∧ coord b B s t ∈ domain := by
  have hl := w.lo.trans ht.1
  have hu : t+1 ≤ B := by
    have he := ht.2
    rw [point,Nat.cast_sub hn,Nat.cast_one,mul_one] at he
    linarith only [he,w.hi]
  exact ⟨location w.base w.scale w.left (w.ordered.le.trans w.right) hl hu,
    location w.base w.scale (w.left.trans w.ordered.le) w.right hl hu⟩

theorem strip (hn : 0 < n) (hc : Curved g u v) (ht : t ∈ between A 1 n) :
    sep B h r s/5 ≤ speed u b B h s t - speed u b B h r t ∧
    speed u b B h s t - speed u b B h r t ≤ 1-sep B h r s/5 := by
  obtain ⟨hx,hy⟩ := w.inside hn (Set.Ioo_subset_Icc_self ht)
  obtain ⟨k,hl,hu,he⟩ := slope_ratio hc hx hy (moves w.base w.scale w.ordered t)
  have hid : speed u b B h s t - speed u b B h r t = k*sep B h r s := by
    rw [speed,speed,← mul_sub,he,width w.base w.scale,sep]
    have hb := w.base
    have hB := w.scale
    field_simp
  rw [hid]
  obtain ⟨hp,hq⟩ := w.sep_bounds
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  · linarith only [mul_le_mul_of_nonneg_right hu hp.le,hq]

theorem falls (hn : 0 < n) (hc : Curved g u v) :
    AntitoneOn (fun t => speed u b B h s t - speed u b B h r t) (between A 1 n) := by
  have hd (t : ℝ) (ht : t ∈ between A 1 n) :
      HasDerivAt (fun t => speed u b B h s t - speed u b B h r t)
        (bend v b B h s t - bend v b B h r t) t := by
    obtain ⟨hx,hy⟩ := w.inside hn (Set.Ioo_subset_Icc_self ht)
    exact ((along w.scale hc h hy).2.sub (along w.scale hc h hx).2)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  obtain ⟨hx,hy⟩ := w.inside hn (Set.Ioo_subset_Icc_self (interior_subset ht))
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (hc.decreasing hx hy (moves w.base w.scale w.ordered t).le)
    (div_nonneg (mul_nonneg w.mode.le w.base.le) w.scale.le))

end Span

end Lumen.ParentPhases
end
