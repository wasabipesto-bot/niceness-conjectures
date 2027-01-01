import DCRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translated
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing Lumen.DigitCenter Lumen.Saving
open scoped BigOperators Classical
variable {b i d D M H : ℕ} {c γ N ξ X G R K β : ℝ} {k : ℤ × ℤ}

def steps (G β : ℝ) : ℕ := ⌊G⁻¹/β⌋₊

theorem steps_le (hg : 0 < G) (hb : 0 < β) : (steps G β:ℝ)*β ≤ G⁻¹ :=
  (le_div_iff₀ hb).mp (Nat.floor_le (by positivity))

theorem steps_lower (hg : 16 ≤ G) (hb : 0 < β) (hs : G^5*β ≤ 1) :
    1 ≤ 2*G*((steps G β:ℝ)*β) ∧ 1 ≤ (G^3)⁻¹*(steps G β:ℝ) ∧ 0 < steps G β := by
  have gp : 0 < G := by linarith
  have gp' : 1 ≤ G := by linarith
  have h2 : 2*G^4 ≤ G^5 := by
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ G by linarith) (pow_nonneg gp.le 4)
    refine hh.trans ?_
    rw [show G*G^4 = G^5 by ring]
  have hm : 2*G^4*β ≤ 1 := (mul_le_mul_of_nonneg_right h2 hb.le).trans hs
  have h1 : 2*G*β ≤ 1 := by
    apply le_trans _ hm
    gcongr
    exact le_self_pow₀ gp' (by decide)
  have ht : G⁻¹ < ((steps G β:ℝ)+1)*β :=
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  have hu : 1 < G*(((steps G β:ℝ)+1)*β) := by
    simpa [gp.ne'] using mul_lt_mul_of_pos_left ht gp
  have hl : 1 ≤ 2*G*((steps G β:ℝ)*β) := by linarith only [hu,h1]
  have hG : G^3 ≤ (steps G β:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*G*β by positivity)
    linarith only [hl,hm]
  exact ⟨hl,by rw [inv_mul_eq_div,le_div_iff₀ (pow_pos gp 3),one_mul]; exact hG,
    Nat.cast_pos.mp ((pow_pos gp 3).trans_le hG)⟩

theorem high_scale (hg : 0 < G) (hl : 1 ≤ 2*G*((H:ℝ)*β)) (hb : 0 < β)
    (hk : 2*G^7 ≤ K) : 1 ≤ ((G^3)⁻¹)^2*(H*β*K) := by
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ (H:ℝ)*β by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hl (sq_nonneg (G^3))]

end Lumen.Translated
end
