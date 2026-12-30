import SDTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

variable {R N ξ B U w : ℝ} {u v k : ℤ}

theorem speed_deriv (R : ℝ) (u v : ℤ) (t : ℝ) :
    HasDerivAt (speed R u v) (R*bend u v t) t := by
  have h := hasDerivAt_id' t
  have he := ((h.const_mul (2*u:ℝ)).add ((h.pow 2).const_mul (3*v:ℝ))).const_mul R
  unfold speed bend
  convert he using 1
  push_cast
  ring

def grid (ξ N x : ℝ) := (x+ξ)/N

theorem grid_mem (hn : 0 < N) {x : ℝ} (hx : x ∈ between k 1 n) :
    grid ξ N x ∈ spanGrid k ξ N n := by
  have hi := hx.2
  rw [point,mul_one] at hi
  exact ⟨(div_lt_div_iff_of_pos_right hn).mpr (by linarith [hx.1]),
    (div_lt_div_iff_of_pos_right hn).mpr (by linarith)⟩

theorem speed_range (hr : 0 < R) (hn : 0 < N)
    (hw : ((n-1:ℕ):ℝ)/N ≤ w) (hs : R/N*w*U ≤ 1)
    (hu : ∀ t ∈ spanGrid k ξ N n, |bend u v t| ≤ U)
    {x y : ℝ} (hx : x ∈ spanGrid k ξ N n) (hy : y ∈ spanGrid k ξ N n) :
    speed (R/N) u v x - speed (R/N) u v y ≤ 1 := by
  have hm : (y+x)/2 ∈ spanGrid k ξ N n :=
    ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2]⟩
  have hl : |x-y| ≤ w := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hw,
      show ((k:ℝ)+↑(n-1:ℕ)+ξ)/N - (k+ξ)/N = ((n-1:ℕ):ℝ)/N by ring]
  rw [speed_diff]
  refine (le_abs_self _).trans (le_trans ?_ hs)
  rw [abs_mul,abs_mul,abs_of_pos (div_pos hr hn)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (hu _ hm)
    (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans hl))

/-- Lower and upper bounds on |2u+6vt| may be at different scales. -/
theorem grid_sum (hr : 0 < R) (hn : 0 < N) (hb : 0 < B) (hp : R*B/N^2 ≤ 1/4)
    (hw : ((n-1:ℕ):ℝ)/N ≤ w) (hs : R/N*w*U ≤ 1)
    (hl : ∀ t ∈ spanGrid k ξ N n, B ≤ |bend u v t|)
    (hu : ∀ t ∈ spanGrid k ξ N n, |bend u v t| ≤ U) :
    ‖∑ j ∈ range n, wave (phase R u v (((k:ℝ)+j+ξ)/N))‖ ≤ 13*N/√(R*B) := by
  let F := fun x => phase R u v (grid ξ N x)
  let g := fun x => speed (R/N) u v (grid ξ N x)
  let h := fun x => R/N^2 * bend u v (grid ξ N x)
  have ht (x : ℝ) : HasDerivAt (grid ξ N) (1/N) x :=
    ((hasDerivAt_id' x).add_const ξ).div_const N
  have hF (x : ℝ) : HasDerivAt F (g x) x := by
    have he := (phase_deriv R u v _).comp x (ht x)
    rw [show speed R u v (grid ξ N x)*(1/N) = g x by unfold g speed; ring] at he
    exact he
  have hg (x : ℝ) : HasDerivAt g (h x) x := by
    have he := (speed_deriv (R/N) u v _).comp x (ht x)
    rw [show R/N*bend u v (grid ξ N x)*(1/N) = h x by unfold h; ring] at he
    exact he
  have H := small_span (r:=k) (n:=n) (by positivity) hp
    (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => hF x) (fun x _ => hg x)
    (fun x hx => by
      unfold h
      rw [abs_mul,abs_of_pos (show 0 < R/N^2 by positivity)]
      rw [show R*B/N^2 = R/N^2 * B by ring]
      exact mul_le_mul_of_nonneg_left (hl _ (grid_mem hn hx)) (by positivity))
    (fun _ hx _ hy => speed_range hr hn hw hs hu (grid_mem hn hx) (grid_mem hn hy))
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq hn.le,div_div_eq_mul_div] at H
  simpa only [F,point,mul_one,grid] using H

end Lumen.Second
end
