import TTScales
import STRecord
import HLResponse

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translated
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing Lumen.DigitCenter Lumen.Saving
open scoped BigOperators Classical
variable {b i d D M H : ℕ} {c γ N ξ X G R K β : ℝ} {k : ℤ × ℤ}

theorem match_response (H : ℕ) (N ξ β : ℝ) (k : ℤ × ℤ) :
    Sampled.response H N ξ β k = HighLag.response H N ξ β k.1 k.2 := by
  have he (t : ℝ) : β*Translate.slope k t = KL.speed β k.1 k.2 t := by
    unfold Translate.slope KL.speed
    ring
  simp only [Sampled.response,Sampled.realAvg,Translate.pulse,he]
  rfl

theorem step_size (p : Params G R N D) :
    0 < steps G (R/N) ∧ (steps G (R/N):ℝ)*|R/N| ≤ G⁻¹ := by
  rw [abs_of_pos p.hb]
  exact ⟨(steps_lower p.hg p.hb p.small).2.2,steps_le (by linarith [p.hg]) p.hb⟩

theorem mode (p : Params G R N D) (hD : k ∈ box (D+1))
    (hk : 2*G^7 ≤ (height k:ℝ)) (ξ : ℝ) :
    Sampled.response (steps G (R/N)) N ξ (R/N) k ≤ 833*(G^3)⁻¹ := by
  have hg : 0 < G := by linarith only [p.hg]
  have hu : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [p.hg])
  have hp : 0 < (height k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hd : (height k:ℝ) ≤ D := by
    have hh := mem_box.mp hD
    have h : height k ≤ (D:ℤ) := by omega
    exact_mod_cast h
  have he : max |(k.1:ℝ)| |(k.2:ℝ)| = (height k:ℝ) := by
    unfold height
    push_cast
    rfl
  have hz : 16*((steps G (R/N):ℝ)*(R/N)*(height k:ℝ)) ≤ N := by
    refine le_trans ?_ p.wide
    have hh := (steps_le hg p.hb).trans hu
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hp.le hh).trans hd) (by norm_num)
  obtain ⟨hl,hh,hH⟩ := steps_lower p.hg p.hb p.small
  rw [match_response]
  exact HighLag.saving p.hn p.hb hp hH hz he (by positivity) hh (high_scale hg hl p.hb hk) ξ

theorem high_mode (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) (hid : i ≤ d)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hD : k ∈ box (cutoff b i c γ+1)) (hk : k ∉ box (radius b (splitIndex c i)+1)) (ξ : ℝ) :
    let β := level b i c / N
    let G := (b:ℝ)^(γ*i)
    Sampled.response (steps G β) N ξ β k ≤ 833*(G^3)⁻¹ := by
  rw [mem_radius,not_le] at hk
  have h1 : 100 ≤ γ*i := by linarith only [(div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)]
  exact mode (record_params hb hc hγ hgap hi hid hN) hD
    ((radius_lower hb (lt_min_iff.mp hgap).1 h1).trans hk.le) ξ

end Lumen.Translated
end
