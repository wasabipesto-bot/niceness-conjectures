import CSRecord
import EPFactor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def C : ℝ := (64+36*π^2)+(32+40*π+36*π^2)+√(16*π^2+1024*π+837)
def ratio (b : ℕ) (γ : ℝ) := 16/(b:ℝ)^(γ/2)

theorem C_pos : 0 < C := by unfold C; positivity

theorem cost_eq (b i : ℕ) (γ : ℝ) :
    (4:ℝ)^i * Redraw.cost b i γ * 4^i = C * ratio b γ ^ i := by
  change (4:ℝ)^i * (C*(b:ℝ)^(-(γ*i/2))) * 4^i = _
  rw [ratio,div_pow,← rpow_mul_natCast (Nat.cast_nonneg b),
    show γ/2*(i:ℝ) = γ*i/2 by ring,rpow_neg (Nat.cast_nonneg b),
    show (16:ℝ) = 4*4 by norm_num,mul_pow]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The first increment has index T+1. Reserve the final term as a telescoping remainder. -/
theorem accumulate (f : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/2) (hd : T ≤ d)
    (h : ∀ i, T < i → i ≤ d → |f i - f (i-1)| ≤ C*q^i) :
    |f d - f T| + 2*C*q^(d+1) ≤ 2*C*q^(T+1) := by
  induction d,hd using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h₀ := ih fun j hj hjk => h j hj (by omega)
    have h₁ := h (k+1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*q^(k+1) from
      mul_nonneg C_pos.le (by positivity))
    rw [pow_succ q (k+1)]
    linarith only [h₀,h₁,h₂,abs_sub_le (f (k+1)) (f k) (f T)]

end Lumen.UniformTransfer
end
