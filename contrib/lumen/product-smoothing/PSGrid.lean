import PSAverage

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

theorem in_torus (z : ℝ × ℝ) : InSquare (torus z) :=
  ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

theorem record_error (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hq : cutoff b i c γ ≤ q) (hf : Small f) (ht : Flat (b^splitIndex c i) f)
    (G : ℤ → ℂ) (hg : ∀ j ∈ window ξ N (1/2) (1/4), ‖G j‖ ≤ 1) :
    let W := window ξ N (1/2) (1/4)
    let Z := points (level b i c) N ξ
    ‖test W Z G (smooth q (cutoff b i c γ) f) - test W Z G f‖ ≤
      (64+36*π^2)*(b:ℝ)^(-(γ*i/2)) := by
  have hp : 0 < b := by omega
  have hd : 0 < cutoff b i c γ := Nat.ceil_pos.mpr (by positivity)
  have h := fine hb hc hγ hgap hi hid hdb hN ξ
  let ρ := (b:ℝ)^(-(splitIndex c i:ℝ)-γ*i/2)
  have hr : 0 < ρ := by unfold ρ; positivity
  have h1 : 64/((cutoff b i c γ:ℝ)*ρ) ≤ 64*(b:ℝ)^(-(γ*i/2)) := by
    rw [rpow_neg (Nat.cast_nonneg b),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (cutoff_width hb i c γ)
  dsimp only
  refine (grid_error (Z:=points (level b i c) N ξ) hd hq hr (by positivity) hf ht
    (fun _ _ => in_torus _) hg).trans ?_
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))).trans_eq
    (by ring)

/-- Simultaneous bounds for the same function, on a digit-compatible mesh. -/
theorem product_smoothing (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hf : Small f) (ht : Flat (b^splitIndex c i) f) :
    let D := cutoff b i c γ
    let Q := meshSize b (splitIndex c i) D
    let F := smooth Q D f
    let W := window ξ N (1/2) (1/4)
    let Z := points (level b i c) N ξ
    b^splitIndex c i ∣ Q ∧ 2*D < Q ∧ Small F ∧
    (∀ z w, ‖F z - F w‖ ≤ 8*π*D*(|z.1-w.1|+|z.2-w.2|)) ∧
    ∀ G : ℤ → ℂ, (∀ j ∈ W, ‖G j‖ ≤ 1) →
      ‖test W Z G F - test W Z G f‖ ≤ (64+36*π^2)*(b:ℝ)^(-(γ*i/2)) := by
  have hp : 0 < b := by omega
  have hd : 0 < cutoff b i c γ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨hm,hq⟩ := compatible hb (splitIndex c i) (cutoff b i c γ)
  have hl : cutoff b i c γ ≤ meshSize b (splitIndex c i) (cutoff b i c γ) := by omega
  exact ⟨hm,hq,sup_bound hd hl hf,lipschitz hd hl hf,
    record_error hb hc hγ hgap hi hid hdb hN ξ hl hf ht⟩

end Lumen.ProductTest
end
