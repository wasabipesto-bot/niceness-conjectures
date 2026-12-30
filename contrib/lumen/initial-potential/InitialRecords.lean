import ScaleInputs

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

open Lumen.Tail (total)

theorem first_pos (p : ℕ) : 0 < firstDepth p :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

variable (v : ℕ → ℕ)

theorem fixed (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (h : Taylor.coeff 800 4 ≤ log p/100) (hs : 8*s ≤ p*R) (hd : firstDepth p ≤ s) :
    total p R v a₀ (firstDepth p) - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hn : 1 ≤ 800 := by decide
  have hz := plain_data hn h hs ((first_pos p).trans_le hd)
  exact fixed_bridge (fun _ => Indexed.vacant p R) v hp ha ha' hc hR
    (first p).1 (first p).2 hd (ready (by decide) (by decide) h)
    hv (coeff_one hn) h le_rfl hz (vacant (by norm_num))

theorem growing {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (h : Taylor.coeff (block a) 4 ≤ log p/100) (hs : 8*s ≤ p*R) (hd : firstDepth p ≤ s) :
    total p R v a₀ (firstDepth p) - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hn : 10 ≤ block a := by unfold block; omega
  have ha₁ : a+1 ≤ block a := by unfold block; omega
  have hL : (a+1)*((a+1)*(block a+46)) ≤ block a * block a * (block a+46) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha₁ ha₁)
  have hz := plain_data (by omega : 1 ≤ block a) h hs ((first_pos p).trans_le hd)
  exact growing_bridge (fun _ => Indexed.vacant p R) v hp ha ha' hc hR
    (first p).1 (first p).2 hd (ready hn hL h) hv (coeff_one (by omega)) h le_rfl hz
    (vacant (by norm_num))

end Lumen.Initial
end
