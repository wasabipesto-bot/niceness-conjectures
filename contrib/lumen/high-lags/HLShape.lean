import NVWindow
import SDGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

def rate (T N ξ : ℝ) (u v : ℤ) (x : ℝ) := T/N * bend u v (grid ξ N x)

def signal (T N ξ : ℝ) (u v : ℤ) (x : ℝ) := speed T u v (grid ξ N x)

theorem derivative (T N ξ : ℝ) (u v : ℤ) (x : ℝ) :
    HasDerivAt (signal T N ξ u v) (rate T N ξ u v x) x := by
  have hg : HasDerivAt (grid ξ N) (1/N) x := ((hasDerivAt_id' x).add_const ξ).div_const N
  have he := (speed_deriv T u v _).comp x hg
  rw [show T*bend u v (grid ξ N x)*(1/N) = rate T N ξ u v x by unfold rate; ring] at he
  exact he

theorem curvature (T N ξ : ℝ) (u v : ℤ) (x : ℝ) :
    HasDerivAt (rate T N ξ u v) (T*(6*v)/N^2) x := by
  have hg : HasDerivAt (grid ξ N) (1/N) x := ((hasDerivAt_id' x).add_const ξ).div_const N
  have he := (((hg.const_mul (6*v:ℝ)).const_add (2*u:ℝ)).const_mul (T/N))
  unfold rate bend
  convert he using 1
  ring

theorem ordered (ht : 0 < T) (hn : 0 < N) (u v : ℤ) (ξ : ℝ) (s : Set ℝ) :
    MonotoneOn (rate T N ξ u v) s ∨ AntitoneOn (rate T N ξ u v) s := by
  have hm : Monotone (grid ξ N) :=
    fun _ _ h => div_le_div_of_nonneg_right (add_le_add_left h ξ) hn.le
  rcases le_total 0 (v:ℝ) with h|h
  · left
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hm hxy) (by positivity))) (by positivity)
  · right
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonpos_left (hm hxy) (by linarith))) (by positivity)

theorem limits (hk : max |(u:ℝ)| |(v:ℝ)| = K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |bend u v t| ≤ 8*K ∧ |6*(v:ℝ)*t| ≤ 6*|(v:ℝ)| := by
  have hh : |6*(v:ℝ)*t| ≤ 6*|(v:ℝ)| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2
  refine ⟨(abs_add_le _ _).trans ?_,hh⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh,(le_max_left |(u:ℝ)| |(v:ℝ)|).trans hk.le,
    (le_max_right |(u:ℝ)| |(v:ℝ)|).trans hk.le]

end Lumen.HighLag
end
