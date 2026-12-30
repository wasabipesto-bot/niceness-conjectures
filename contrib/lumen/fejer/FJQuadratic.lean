import FJSums
import SDTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

variable {a r M ρ : ℝ} {h n : ℕ}

def quadratic (a r : ℝ) (j : ℕ) := a * (r+j)^2

def cost (n : ℕ) (H : ℕ) (M L : ℝ) :=
  π^2 / 4 * (n/(H:ℝ) + 8*M*√(H*L) + 36/√(H*L))

/-- The second derivative of the h-th harmonic is 2ha in index units. -/
theorem quadratic_moment (ha : a ≠ 0) (hh : 0 < h)
    (hm : 1 ≤ M) (hn : ((n-1:ℕ):ℝ) ≤ M) (r : ℝ) :
    ‖moment (range n) (quadratic a r) h‖ ≤
      4*M*√(h*(2*|a|)) + 9/√(h*(2*|a|)) := by
  let F := fun x : ℝ => (h:ℝ)*a*x^2
  let g := fun x : ℝ => (h:ℝ)*a*2*x
  have hF (x : ℝ) : HasDerivAt F (g x) x := by
    unfold F g
    convert ((hasDerivAt_id' x).pow 2).const_mul ((h:ℝ)*a) using 1
    push_cast
    ring
  have hg (x : ℝ) : HasDerivAt g ((h:ℝ)*a*2) x := by
    simpa only [g,mul_one] using (hasDerivAt_id' x).const_mul ((h:ℝ)*a*2)
  have hc : |(h:ℝ)*a*2| = h*(2*|a|) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg h),abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have he (j : ℕ) : h * quadratic a r j = F (point r 1 j) := by
    rw [quadratic,point,mul_one,← mul_assoc]
  simp_rw [moment,he]
  have hs := Second.second_derivative (r:=r) (μ:=h*(2*|a|)) (by positivity)
    (C:=1) le_rfl hm hn (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => hF x) (fun x _ => hg x) (fun _ _ => hc.ge) (fun _ _ => by rw [hc,one_mul])
  simpa only [mul_one] using hs

theorem quadratic_count (ha : a ≠ 0) (hp : 0 < H) (hr : ρ ≤ 1/(2*H))
    (hm : 1 ≤ M) (hn : ((n-1:ℕ):ℝ) ≤ M) (r : ℝ) :
    (#(hits (range n) (quadratic a r) ρ):ℝ) ≤ cost n H M (2*|a|) := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have hs := sum_bound hp (L:=2*|a|) (by positivity) (zero_le_one.trans hm)
    (fun h => ‖moment (range n) (quadratic a r) h‖)
    (fun _ h => quadratic_moment ha (mem_Ico.mp h).1 hm hn r)
  refine (count hp hr _ _).trans ?_
  rw [card_range]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (n:ℝ)) (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ π^2/(4*H))).trans ?_
  unfold cost
  apply le_of_eq
  have hl : 0 < √(H*(2*|a|)) := by positivity
  field_simp
  ring

end Lumen.Fejer
end
