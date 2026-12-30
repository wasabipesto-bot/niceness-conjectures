import SDDiscrete
import Mathlib.Analysis.Calculus.Darboux

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

variable {r : ℝ} {F g h : ℝ → ℝ}

theorem fixed_sign (hp : 0 < μ)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hl : ∀ t ∈ between r 1 n, μ ≤ |h t|) :
    (∀ t ∈ between r 1 n, μ ≤ h t) ∨ (∀ t ∈ between r 1 n, μ ≤ -h t) := by
  have ho : Set.OrdConnected (h '' between r 1 n) :=
    Set.ordConnected_Ioo.image_hasDerivWithinAt (fun x hx => (hg x hx).hasDerivWithinAt)
  by_contra! H
  obtain ⟨⟨x,hx,h1⟩,y,hy,h2⟩ := H
  have hx' : h x ≤ 0 := by
    by_contra! H'
    exact h1.not_ge (by simpa only [abs_of_pos H'] using hl x hx)
  have hy' : 0 ≤ h y := by
    by_contra! H'
    exact h2.not_ge (by simpa only [abs_of_neg H'] using hl y hy)
  obtain ⟨z,hz,h3⟩ := ho.out ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ (show (0:ℝ) ∈ Set.Icc (h x) (h y)
    from ⟨hx',hy'⟩)
  exact hp.not_ge (by simpa only [h3,abs_zero] using hl z hz)

theorem secant {x y : ℝ} (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t)
    (hx : x ∈ between r 1 n) (hy : y ∈ between r 1 n) (hxy : x < y) :
    ∃ t ∈ between r 1 n, g y - g x = (y-x)*h t := by
  have hs : Set.Icc x y ⊆ between r 1 n := fun _ hz =>
    ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
  have hs' : Set.Ioo x y ⊆ between r 1 n := Set.Ioo_subset_Ioo hx.1.le hy.2.le
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g h hxy
    (fun z hz => (hg z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hg z (hs' hz))
  exact ⟨t,hs' ht,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hxy).ne']⟩

/-- Use the moving unit difference, so that the two mean value steps
take place entirely within the original interval. -/
theorem step_value {x : ℝ} (hx : r ≤ x) (hy : x+1+1 ≤ point r 1 (n-1))
    (hc : ContinuousOn F (Set.Icc r (point r 1 (n-1))))
    (hF : ∀ t ∈ between r 1 n, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ between r 1 n, HasDerivAt g (h t) t) :
    ∃ t ∈ between r 1 n, (F (x+1+1)-F (x+1)) - (F (x+1)-F x) = h t := by
  have hi {z : ℝ} (hz : z ∈ Set.Ioo x (x+1)) :
      z ∈ between r 1 n ∧ z+1 ∈ between r 1 n := by
    obtain ⟨h1,h2⟩ := hz
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hc' : ContinuousOn (fun z => F (z+1)-F z) (Set.Icc x (x+1)) := by
    refine (hc.comp (continuous_id.add continuous_const).continuousOn ?_).sub
      (hc.mono (Set.Icc_subset_Icc hx (by linarith)))
    intro z hz
    obtain ⟨h1,h2⟩ := hz
    change z+1 ∈ Set.Icc _ _
    exact ⟨by linarith,by linarith⟩
  have hd : ∀ z ∈ Set.Ioo x (x+1),
      HasDerivAt (fun u => F (u+1)-F u) (g (z+1)-g z) z := by
    intro z hz
    have h1 : HasDerivAt (fun u : ℝ => u+1) 1 z := (hasDerivAt_id' z).add_const 1
    have h2 := (hF (z+1) (hi hz).2).comp z h1
    rw [mul_one] at h2
    exact h2.sub (hF z (hi hz).1)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ (show x < x+1 by linarith) hc' hd
  obtain ⟨t,ht,he'⟩ := secant hg (hi hz).1 (hi hz).2 (by linarith)
  rw [show x+1-x = 1 by ring,div_one] at he
  rw [show z+1-z = 1 by ring,one_mul] at he'
  exact ⟨t,ht,he.symm.trans he'⟩

end Lumen.Second
end
