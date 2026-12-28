import SignedSize
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

variable {p i N D : ℕ}

def Ready (p N D : ℕ) := (10000:ℝ) * N * D ≤ Real.log p
def Depth (p i : ℕ) := Real.exp (2 * Real.log p / 5) ≤ i

theorem room (hd : 46 ≤ D) (h : Ready p N D) (hi : Depth p i) :
    204000 * (N:ℝ) ≤ Real.log p ∧ 2000*N*D ≤ i := by
  have ha : (46:ℝ) ≤ D := by exact_mod_cast hd
  unfold Ready at h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) N)]
  · have he := (Real.add_one_le_exp (2 * Real.log p / 5)).trans hi
    have hu : (2000:ℝ)*N*D ≤ i := by
      linarith [show 0 ≤ (N:ℝ)*D by positivity]
    exact_mod_cast hu

theorem pays {L : ℕ} {t : ℝ} (hp : 1 ≤ p)
    (hd : 46 ≤ D) (h : Ready p N D) (hi : Depth p i)
    (hL : L ≤ p^D) (ht : |t| ≤ i) :
    ((L:ℝ)*(100^i * Real.exp (2*|t|)))^(2000*N) ≤ ((p:ℝ)^i)^3 := by
  obtain ⟨hl,hm⟩ := room hd h hi
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (L:ℝ)^(2000*N) ≤ (p:ℝ)^i := by
    have hn : L^(2000*N) ≤ p^i := by
      refine (Nat.pow_le_pow_left hL _).trans ?_
      rw [← pow_mul, mul_comm D]
      exact Nat.pow_le_pow_right hp hm
    exact_mod_cast hn
  have h3 : (100:ℝ)^i * Real.exp (2*|t|) ≤ Real.exp (i * 102) := by
    have hc : (100:ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp 100]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc i)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have h4 : (100^i * Real.exp (2*|t|))^(2000*N) ≤ (p:ℝ)^i := by
    refine (pow_le_pow_left₀ (by positivity) h3 (2000*N)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i)]
  rw [mul_pow]
  refine (mul_le_mul h2 h4 (by positivity) (by positivity)).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ (one_le_pow₀ h1) (by decide)

theorem total {J : Type} [Fintype J] [Nonempty J] (z : J → ℂ) (hp : 1 ≤ p)
    (hd : 46 ≤ D) (h : Ready p N D) (hi : Depth p i) (hc : Fintype.card J ≤ p^D)
    (hh : ∀ x, ∃ t : ℝ, |t| ≤ i ∧
      ‖z x‖^(400*N) ≤ (100^i * Real.exp (2*|t|))^(400*N) * (1 / (p:ℝ)^i)) :
    (∑ x, ‖z x‖)^(1000*N) ≤ 1 / (p:ℝ)^i := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ‖z x‖) univ_nonempty
  obtain ⟨t,ht,he⟩ := hh x
  have hs := sum_le_card_nsmul univ (fun j => ‖z j‖) _ hx
  rw [card_univ, nsmul_eq_mul] at hs
  exact (pow_le_pow_left₀ (by positivity) hs _).trans
    (budget (N:=N) hp (by positivity) (pays hp hd h hi hc ht) he)

end Lumen.Family
end
