import RootFailures
import InitialRecords

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}

open Lumen.Tail (total)
open Real (exp log)

theorem uncapped (x : Path p R) (hd : 4*d ≤ p) (hj : j < 2*d)
    (hx : fresh x j (x j)) : 1 ≤ odds x j (x j) := by
  have H (c : Fin R) : 1 ≤ factor p (available p R c) (used x j c) := by
    have hu : used x j c ≤ j := by
      simpa [used] using sum_le_sum (s:=range j) (fun k _ =>
        show (if offset p R (x k) = c then 1 else (0:ℕ)) ≤ 1 by split <;> omega)
    have hm : p-1 ≤ available p R c ∧ available p R c ≤ p := by
      unfold available
      split <;> omega
    have hz : (0:ℝ) < ↑(available p R c - used x j c) := by
      exact_mod_cast (show 0 < available p R c - used x j c by omega)
    rw [factor,ite_eq_left (by omega),one_le_div hz]
    exact_mod_cast (show available p R c - used x j c ≤ p by omega)
  simpa only [odds,ite_eq_left hx] using H (offset p R (x j))

theorem unit_weight (x : Path p R) (hd : 4*d ≤ p) (hj : j ≤ 2*d)
    (hx : legal x j) : 1 ≤ mass x j := by
  induction j with
  | zero => simp [mass,legal,used,weight]
  | succ j ih =>
    obtain ⟨ha,hb⟩ := legal_succ.mp hx
    rw [next_mass]
    exact one_le_mul_of_one_le_of_one_le (ih (by omega) ha) (uncapped x hd hj hb)

theorem early (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hi : 1 ≤ i) (hd : 4*i ≤ p) :
    1 - loss p i ≤ total p R v 2 i ∧ total p R v 2 i ≤ exp (8*(i:ℝ)^2/p) := by
  let X := fun a : Fin (p^(i-1)) => atDepth p R v i (2+p*a.val)
  have he : total p R v 2 i = 𝔼 a, mass (X a) (2*i) := by
    simp only [Tail.total,Average.nu,mul_one,X,atDepth]
  rw [he]
  constructor
  · have H : (𝔼 _a : Fin (p^(i-1)), (1:ℝ)) ≤ 𝔼 a, (mass (X a) (2*i) + bad (X a) i) := by
      apply expect_le_expect
      intro a _
      by_cases hx : legal (X a) (2*i)
      · rw [bad, ite_eq_right (not_not.mpr hx),add_zero]
        exact unit_weight (X a) hd le_rfl hx
      · rw [bad, ite_eq_left hx]
        exact le_add_of_nonneg_left (nonneg _ _)
    rw [expect_const univ_nonempty,expect_add_distrib] at H
    exact sub_le_iff_le_add.mpr (H.trans (add_le_add_right (failures hp h hc hv hi) _))
  · refine le_trans (b := 𝔼 _a : Fin (p^(i-1)), exp (8*(i:ℝ)^2/p))
      (expect_le_expect fun a _ => Initial.early_mass (X a) hd le_rfl) ?_
    rw [expect_const univ_nonempty]

end Lumen.Start
end
