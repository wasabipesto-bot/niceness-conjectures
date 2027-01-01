import SHAverage

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

theorem uncap (hu : bounded R N ξ U) (f : ℝ → ℂ) :
    empirical N ξ (fun t => U (digits R t) * f t) =
      empirical N ξ (fun t => cap U (digits R t) * f t) := by
  unfold empirical
  congr 1
  refine sum_congr rfl fun j hj => ?_
  simp only [cap,hu j hj,ite_true]

theorem compare (hr : 0 < R) (hn : 0 < N) (hw : (H:ℝ)/N ≤ 1/4) (he : R*(H/N) ≤ ε)
    (hf : Small (poly D a)) (hl : Regular D (poly D a)) (hu : bounded R N ξ U)
    (hp : 0 < (#(W N ξ):ℝ)) (hH : 0 < H) :
    ‖empirical N ξ (fun t => U (digits R t)*poly D a (torus (curve R t))) -
      empirical N ξ (fun t => U (digits R t)*
        meanShift H (R/N) (poly D a) t (torus (curve R t)))‖ ≤ loss D H R N ξ ε := by
  have hb := mean_bound hH (g:=fun h => empirical N ξ (original R U (poly D a)) -
      empirical N ξ (linear R N U (poly D a) h))
      (one_shift hr hn hw he hf hl U ξ hp)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hH.ne'),average_linear] at hb
  rw [uncap hu (fun t => poly D a (torus (curve R t))),
    uncap hu (fun t => meanShift H (R/N) (poly D a) t (torus (curve R t)))]
  exact hb

theorem small_cost (hd : (D:ℝ) ≤ R) (hn : 0 < N) (hr : 0 < R)
    (he : R*(H/N) ≤ ε) : cost D H R N ≤ 40*π*ε^2 := by
  calc
    _ ≤ 40*π*R*R*(H/N)^2 := by unfold cost; gcongr
    _ = 40*π*(R*(H/N))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by positivity)

theorem end_cost (hn : 8 ≤ N) (ξ : ℝ) (hw : (H:ℝ)/N ≤ ε) :
    0 < (#(W N ξ):ℝ) ∧ 4*H/#(W N ξ) ≤ 32*ε := by
  have hn' : 0 < N := by linarith
  have hc : N ≤ 8*(#(W N ξ):ℝ) := by
    have h := (abs_lt.mp (window_card hn' (by norm_num : (0:ℝ) < 1/4) ξ (1/2))).1
    unfold W
    linarith
  have hp : 0 < (#(W N ξ):ℝ) := by linarith
  refine ⟨hp,le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 32))⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hp hn']
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg H)]

end Lumen.Shift
end
