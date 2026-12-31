import PTTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Strips
open Finset Real Lumen.NearVertex Lumen.ShellEnergy Lumen.Saving Lumen.PolyTest
open Lumen.KL (wave unit_wave)
open Lumen.Fejer (Near hits moment)
open scoped BigOperators Classical
variable {s : Finset ℤ} {z : ℤ → ℝ × ℝ} {B L H i d b : ℕ} {N ξ ε δ Y c γ : ℝ}

def modes (s : Finset ℤ) (z : ℤ → ℝ × ℝ) (L : ℕ) (ε : ℝ) :=
  ∀ k ∈ box (L+1), k ≠ (0,0) → ‖∑ j ∈ s, character k (z j)‖ ≤ #s*ε

def points (R N ξ : ℝ) (j : ℤ) := torus (curve R (sample ξ N j))

def spike (k p : ℤ × ℤ) : ℂ := if p = k then 1 else 0

theorem spike_poly {k : ℤ × ℤ} (hk : k ∈ box (L+1)) (x : ℝ × ℝ) :
    poly L (spike k) x = character k x := by
  simp [poly,spike,ite_mul,hk]

theorem unnormalize {f : ℤ → ℂ} (h : ‖(∑ j ∈ s, f j) / (#s:ℂ)‖ ≤ ε) :
    ‖∑ j ∈ s, f j‖ ≤ #s*ε := by
  by_cases hs : s = ∅
  · simp [hs]
  have hp : 0 < (#s:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hp] at h
  exact h.trans_eq (mul_comm _ _)

theorem record_modes (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ) :
    modes (window ξ N (1/2) (1/4)) (points (level b i c) N ξ)
      (2*cutoff b i c γ) ((b:ℝ)^(-5*γ*i)) := by
  intro k hk hk0
  have ha : Bounded (cells b i c γ) (2*cutoff b i c γ) (fun _ => spike k) := by
    intro u _ x
    rw [spike_poly hk,character,unit_wave]
  have h := equation_four hb hc hγ hgap hi hid hdb hN ha ξ
  simp only [target,mean_poly,spike,ite_eq_right (Ne.symm hk0),mul_zero,sum_const_zero,
    sub_zero] at h
  apply unnormalize
  simpa only [observed,spike_poly hk,points] using h

end Lumen.Strips
end
