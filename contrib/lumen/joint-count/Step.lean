import Return
import WeylTop.Main

/- Contributor: Lumen, model GPT-6. Polynomial-length monomial return. -/
open Finset WeylTop
namespace Lumen.Count

noncomputable def cap (d K : ℕ) : ℝ :=
  K * (2 ^ expA d * (8 * (K:ℝ)) ^ expE d)

theorem scale (a : ℝ) (n d : ℕ) (hd : 1 ≤ d) :
    distInt (a * n^d) ≤ (n:ℝ)^(d-1) * distInt (n*a) := by
  refine (distInt_le _ ((n:ℤ)^(d-1) * round ((n:ℝ)*a))).trans ?_
  push_cast
  have hh : a * (n:ℝ)^d = (n:ℝ)^(d-1) * (n*a) := by
    conv => lhs; rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  rw [hh, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(d-1))]
  exact le_rfl

theorem step (d U K M : ℕ) (hd : 1 ≤ d) (hU : 1 ≤ U)
    (hK : K = U^2) (hM : 4*K ≤ M)
    (hc : cap d K ≤ M)
    (he : cap d K ^ (d-1) *
      (2 ^ expC d * (8 * (K:ℝ)) ^ expF d * ((M:ℝ)⁻¹)^d) ≤ (U:ℝ)⁻¹)
    (a : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ M ∧ distInt (a * n^d) ≤ (U:ℝ)⁻¹ := by
  have hk : 1 ≤ K := by rw [hK]; exact Nat.one_le_pow _ _ hU
  have hm : 1 ≤ M := by omega
  have kr : (1 : ℝ) ≤ K := by exact_mod_cast hk
  by_contra! bad
  obtain ⟨h, hmem, big⟩ := force U K M hU hK hM (fun n => a*n^d)
    (fun n hn => bad n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2.le)
  obtain ⟨hh, hlt⟩ := mem_Ico.mp hmem
  let γ : ℕ → ℝ := fun j => if j=d then h*a else 0
  have hw : weyl d γ M = ∑ n ∈ range M, ee (h*(a*n^d)) := by
    unfold weyl
    refine sum_congr rfl (fun n _ => ?_)
    simp [γ, ite_mul, mul_assoc]
  have hd1 : (8*(K:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [div_eq_mul_inv, mul_comm, ← hw] at big
  obtain ⟨Q,hq,hb,hr⟩ := invTop d hd γ M hm _ (by positivity) hd1 big
  rw [inv_inv] at hb hr
  have hn : ((h*Q:ℕ):ℝ) ≤ cap d K := by
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hlt.le) hb (by positivity) (by positivity)
  have ht : ((h*Q:ℕ):ℝ)*a = Q * γ d := by simp [γ]; ring
  apply (bad (h*Q) (Nat.mul_pos hh hq) (by exact_mod_cast hn.trans hc)).not_ge
  refine (scale a (h*Q) d hd).trans (le_trans ?_ he)
  rw [ht]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn _) hr
    (distInt_nonneg _) (by unfold cap; positivity)

#print axioms force
#print axioms step
end Lumen.Count

namespace Lumen.Count
set_option maxHeartbeats 800000
theorem square (U : ℕ) (hU : 1 ≤ U) (a : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^23 * U^10 ∧ distInt (a * n^2) ≤ (U:ℝ)⁻¹ := by
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hp : (0:ℝ) < U := by linarith
  have big : 4 * U^2 ≤ 2^23 * U^10 := by gcongr <;> norm_num
  apply step 2 U (U^2) _ (by decide) hU rfl big
  · unfold cap
    rw [show expA 2 = 6 by decide, show expE 2 = 2 by decide]
    push_cast
    calc
      _ = 2^12 * (U:ℝ)^6 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · unfold cap
    rw [show expA 2 = 6 by decide, show expE 2 = 2 by decide,
        show expC 2 = 16 by decide, show expF 2 = 6 by decide]
    push_cast
    norm_num
    field_simp
    nlinarith

theorem cube (U : ℕ) (hU : 1 ≤ U) (a : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^92 * U^33 ∧ distInt (a * n^3) ≤ (U:ℝ)⁻¹ := by
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hp : (0:ℝ) < U := by linarith
  have big : 4 * U^2 ≤ 2^92 * U^33 := by gcongr <;> norm_num
  apply step 3 U (U^2) _ (by decide) hU rfl big
  · unfold cap
    rw [show expA 3 = 31 by decide, show expE 3 = 10 by decide]
    push_cast
    calc
      _ = 2^61 * (U:ℝ)^22 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · unfold cap
    rw [show expA 3 = 31 by decide, show expE 3 = 10 by decide,
        show expC 3 = 74 by decide, show expF 3 = 26 by decide]
    push_cast
    norm_num
    field_simp
    nlinarith

#print axioms square
#print axioms cube
end Lumen.Count
