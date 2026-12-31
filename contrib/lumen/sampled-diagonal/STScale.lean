import STBoth

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

theorem scaled_cost {X G : ℝ} (s : Scale X G R D M) (h : H*|β| ≤ G⁻¹) :
    cost D H β (width M) ≤ 512*π*(G^3)⁻¹ := by
  have hg := s.g_pos
  have hx := s.x_pos
  have hw : width M ≤ 1/(X*G^3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) s.lower
  unfold cost
  calc
    _ = 256*π*D*(H*|β|)*width M := by ring
    _ ≤ 256*π*(2*X*G)*G⁻¹*(1/(X*G^3)) := by
      have := s.freq
      have := s.width_pos
      gcongr
    _ = _ := by field_simp; ring

theorem total_cost (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (h : H*|β| ≤ (b:ℝ)^(-(γ*i))) :
    2*cost (cutoff b i c γ) H β (width (cells b i c γ)) + 4*(b:ℝ)^(-5*γ*i) ≤
      (1024*π+4)*(b:ℝ)^(-3*γ*i) := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  have h2 := (lt_min_iff.mp hgap).2
  have s := record_scale (i:=i) (γ:=γ) hb hc.le (by linarith only [h2,hγ])
    (by linarith only [h2,hγ]) (by linarith only [h1])
  have hp := Nat.cast_nonneg (α:=ℝ) b
  rw [rpow_neg hp] at h
  have hcst := scaled_cost s h
  rw [← rpow_mul_natCast hp,← rpow_neg hp,
    show -(γ*(i:ℝ)*↑(3:ℕ)) = -3*γ*i by push_cast; ring] at hcst
  have he : (b:ℝ)^(-5*γ*i) ≤ (b:ℝ)^(-3*γ*i) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by linarith only [h1])
  linarith only [hcst,he]

end Lumen.Sampled
end
