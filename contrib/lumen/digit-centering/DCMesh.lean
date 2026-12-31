import DCVariance

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

def differenceTest (b m : ℕ) (φ : ℝ × ℝ → ℂ) := residual (b^(m-1)) b φ

theorem prepare (hb : 2 ≤ b) (hm : 0 < m) (D : ℕ) (h : UnitTest φ) (ht : Flat (b^m) φ) :
    let f := differenceTest b m φ
    Small f ∧ Flat (b^m) f ∧ Centered (b^(m-1)) ((2*D+1)*b) f ∧
      input (meshSize b m D) f ≤ 1 := by
  have h0 : 0 < b := by omega
  have hp : 0 < b^(m-1) := by positivity
  have he : b^(m-1)*b = b^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
  have hv : Flat (b^(m-1)*b) φ := he.symm ▸ ht
  have hf := flat h0 hv
  rw [he] at hf
  have hc := centered hp h0 (show 0 < 2*D+1 by omega) hv
  rw [mul_comm b (2*D+1)] at hc
  have hi := input_one hp h0 (show 0 < 2*D+1 by omega) hv h
  rw [← mul_assoc,he,mul_comm] at hi
  exact ⟨small hp h0 h,hf,hc,hi⟩

theorem spectral (hb : 2 ≤ b) (hm : 0 < m) (hd : 0 < D) (h : UnitTest φ)
    (ht : Flat (b^m) φ) :
    let q := meshSize b m D
    let f := differenceTest b m φ
    let c := coeff q D f
    c (0,0) = 0 ∧ (∑ k ∈ box (D+1), ‖c k‖^2) ≤ 1 ∧
      low q D (radius b m) f ≤ 16*π^2*(b:ℝ)^(2-4*(m:ℝ)/3) := by
  have h0 : 0 < b := by omega
  have he : meshSize b m D = b^(m-1)*((2*D+1)*b) := by
    unfold meshSize
    rw [← mul_assoc,mul_comm (b^(m-1)),mul_assoc,← pow_succ,Nat.sub_add_cancel hm]
  have hq : D ≤ meshSize b m D := by have := (compatible hb m D).2; omega
  obtain ⟨hs,_,hc,hi⟩ := prepare hb hm D h ht
  dsimp only
  refine ⟨?_,(energy hd hq _).trans hi,?_⟩
  · rw [he]
    rw [he] at hq
    have hz := individual (by positivity) (by positivity) hd hq hc hs (0,0)
    simpa [height] using hz
  · rw [he] at hi hq ⊢
    refine (low_energy (by positivity) (by positivity) hd hq hc _).trans ?_
    refine (mul_le_of_le_one_right (sq_nonneg _) hi).trans ?_
    have e := radius_scale hb hm
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e]

end Lumen.DigitCenter
end
