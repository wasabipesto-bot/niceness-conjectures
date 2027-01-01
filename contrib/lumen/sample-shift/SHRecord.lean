import SHCompare

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

theorem control_loss (hd : (D:ℝ) ≤ R) (hr : 8 ≤ R) (hn : R ≤ N)
    (he : R*(H/N) ≤ ε) (hu : ε ≤ 1/4)
    (hp : probability R N ξ 1 (4*ε) ≤ 9*π^2*ε) :
    0 < (#(W N ξ):ℝ) ∧ (H:ℝ)/N ≤ 1/4 ∧
      loss D H R N ξ ε ≤ (32 + 40*π + 36*π^2)*ε := by
  have hN : 0 < N := by linarith
  have hw : (H:ℝ)/N ≤ ε := (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ R)).trans he
  have h0 : 0 ≤ ε := le_trans (by positivity) hw
  have ht := (small_cost hd hN (by linarith) he).trans
    (mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith) (by positivity))
  obtain ⟨hc,hb⟩ := end_cost (hr.trans hn) ξ hw
  refine ⟨hc,hw.trans hu,?_⟩
  unfold loss
  linarith only [ht,hb,hp]

theorem scale_bounds {X G : ℝ} {M : ℕ} (g : Scale X G R D M) :
    8 ≤ R ∧ (D:ℝ) ≤ R ∧ G⁻¹ ≤ 1/4 := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (Nat.cast_pos.mp g.count_pos : 1 ≤ M)
  have hs := g.short
  rw [width,mul_one_div,div_le_iff₀ (mul_pos (by norm_num) g.count_pos)] at hs
  refine ⟨by linarith only [hm,g.size],by linarith only [hm,hs,g.size],?_⟩
  rw [← one_div,div_le_div_iff₀ g.g_pos (by norm_num)]
  linarith only [g.hg]

theorem translation (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hH : 0 < H) (hstep : H*(level b i c/N) ≤ (b:ℝ)^(-(γ*i)))
    (hf : Small (poly (cutoff b i c γ) a))
    (hl : Regular (cutoff b i c γ) (poly (cutoff b i c γ) a))
    (hu : bounded (level b i c) N ξ U) :
    let R := level b i c
    let F := poly (cutoff b i c γ) a
    ‖empirical N ξ (fun t => U (digits R t)*F (torus (curve R t))) -
      empirical N ξ (fun t => U (digits R t)*
        meanShift H (R/N) F t (torus (curve R t)))‖ ≤
      (32 + 40*π + 36*π^2)*(b:ℝ)^(-(γ*i)) := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  have h2 := (lt_min_iff.mp hgap).2
  have hc' : c ≤ 1 := by linarith only [hγ,h2]
  have hs := record_scale (i:=i) (γ:=γ) hb hc.le hc' (by linarith only [hγ,h2])
    (by linarith only [h1])
  obtain ⟨hr,hd,he⟩ := scale_bounds hs
  rw [← rpow_neg (Nat.cast_nonneg b)] at he
  have hn := sample_size hb hc.le hc' hγ.le (by linarith only [h1]) hid hN
  rw [show (H:ℝ)*(level b i c/N) = level b i c*(H/N) by ring] at hstep
  obtain ⟨hp,hw,hcost⟩ := control_loss hd hr hn hstep he (coarse hb hc hγ hgap hi hid hdb hN ξ)
  exact (compare hs.r_pos (hs.r_pos.trans_le hn) hw hstep hf hl hu hp hH).trans hcost

end Lumen.Shift
end
