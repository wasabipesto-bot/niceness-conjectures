import KLMean
import Mathlib.Analysis.Calculus.Deriv.Pow

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

variable {R N ξ : ℝ} {u v a k : ℤ}

def phase (R : ℝ) (u v : ℤ) (t : ℝ) := R*(u*t^2+v*t^3)
def speed (R : ℝ) (u v : ℤ) (t : ℝ) := R*(2*u*t+3*v*t^2)
def bend (u v : ℤ) (t : ℝ) := 2*u+6*v*t

theorem phase_deriv (R : ℝ) (u v : ℤ) (t : ℝ) :
    HasDerivAt (phase R u v) (speed R u v t) t := by
  have h := hasDerivAt_id' t
  have he := (((h.pow 2).const_mul (u:ℝ)).add ((h.pow 3).const_mul (v:ℝ))).const_mul R
  unfold phase speed
  convert he using 1
  push_cast
  ring

theorem speed_diff (R : ℝ) (u v : ℤ) (x y : ℝ) :
    speed R u v y - speed R u v x = R*(y-x)*bend u v ((x+y)/2) := by
  unfold speed bend
  ring

theorem speed_order {r h : ℝ} (hr : 0 ≤ R)
    (ho : (∀ t ∈ between r h n, 0 ≤ bend u v t) ∨
          (∀ t ∈ between r h n, bend u v t ≤ 0)) :
    MonotoneOn (speed R u v) (between r h n) ∨ AntitoneOn (speed R u v) (between r h n) := by
  have hm {x y : ℝ} (hx : x ∈ between r h n) (hy : y ∈ between r h n) :
      (x+y)/2 ∈ between r h n :=
    ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  rcases ho with ho | ho
  · left
    intro x hx y hy hxy
    rw [← sub_nonneg,speed_diff]
    exact mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hxy)) (ho _ (hm hx hy))
  · right
    intro x hx y hy hxy
    rw [← sub_nonpos,speed_diff]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (sub_nonneg.mpr hxy)) (ho _ (hm hx hy))

def spanGrid (k : ℤ) (ξ N : ℝ) (n : ℕ) :=
  Set.Ioo (((k:ℝ)+ξ)/N) (((k:ℝ)+↑(n-1:ℕ)+ξ)/N)

theorem on_grid (k : ℤ) (ξ N : ℝ) (j : ℕ) :
    point (((k:ℝ)+ξ)/N) (1/N) j = ((k:ℝ)+j+ξ)/N := by
  unfold point
  ring

/-- The unnormalised sum over j = k,...,k+n-1, with β = R/N. -/
theorem shifted_grid (hd : 0 < δ) (hd' : δ ≤ 1/2) (hr : 0 ≤ R) (hn : 0 < N)
    (hf : ∀ t ∈ spanGrid k ξ N n, (a:ℝ)+δ ≤ (R/N)*(2*u*t+3*v*t^2) ∧
      (R/N)*(2*u*t+3*v*t^2) ≤ a+1-δ)
    (ho : (∀ t ∈ spanGrid k ξ N n, 0 ≤ bend u v t) ∨
          (∀ t ∈ spanGrid k ξ N n, bend u v t ≤ 0)) :
    ‖∑ j ∈ range n, wave (phase R u v (((k:ℝ)+j+ξ)/N))‖ ≤ 2/(π*δ) := by
  have he : spanGrid k ξ N n = between (((k:ℝ)+ξ)/N) (1/N) n := by
    rw [between,on_grid,spanGrid]
  rw [he] at hf ho
  simp_rw [← on_grid]
  have hc : ContinuousOn (phase R u v) (Set.Icc (((k:ℝ)+ξ)/N)
      (point (((k:ℝ)+ξ)/N) (1/N) (n-1))) :=
    fun t _ => (phase_deriv R u v t).continuousAt.continuousWithinAt
  have H := first_derivative (n:=n) (a:=a) hd hd' (one_div_pos.mpr hn) hc
    (fun t _ => phase_deriv R u v t) (fun t ht => by
      rw [speed,show 1/N*(R*(2*u*t+3*v*t^2)) = R/N*(2*u*t+3*v*t^2) by ring]
      exact hf t ht) (speed_order hr ho)
  exact H.1.trans H.2

end Lumen.KL
end
