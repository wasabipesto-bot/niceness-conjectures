import Iteration

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

open Lumen.Indexed (Extras family)

omit [NeZero p] [NeZero R] in
/-- Readiness at the final short depth suffices. -/
theorem earlier {extra : Extras p R} (hz : Data extra (s-1) n s M) (hi : i < s) :
    Data extra i n s M := by
  refine ⟨hz.stop,hi,hz.size,?_,hz.scale⟩
  intro a
  obtain ⟨hc,ha,ht,hd⟩ := hz.more a
  exact ⟨hc,ha,ht,fun h q => lt_of_le_of_lt (by omega : i ≤ s-1) (hd h q)⟩

variable (extra : Extras p R) (v : ℕ → ℕ)

theorem fixed (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hd : Depth p d)
    (h : Ready p 1 (9*(800+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff 800 M ≤ K)
    (hz : Data extra (s-1) 800 s M)
    (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A (family 800 s extra) v a₀ K i ≤ U)
    (hm : m ≤ s) :
    A (family 800 s extra) v a₀ K m ≤ (801*U+1) * exp (m*rate p R 800 s K) := by
  have big := (Family.room (by decide) h hd).2
  have hx : R^2 ≤ (p^8)^2 := by
    rw [← pow_mul]
    exact hR.trans (Nat.pow_le_pow_right hp.pos (by decide))
  have hr : R ≤ p^8 := le_of_not_gt fun e =>
    hx.not_gt (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide))
  have he := enough hp.two_le hr (by omega : (8+2)*1000 ≤ d)
  rw [show (801:ℝ) = (↑(800:ℕ):ℝ)+1 by norm_num]
  refine iterate _ v a₀ K hk hC (by decide) he (by omega) hU init hm ?_
  intro i hi hs
  exact fixed_record extra (i+1) hp ha ha' hc hR
    (le_trans hd (by exact_mod_cast hi : (d:ℝ) ≤ i)) h
    (hv _) (hv _) (hv _) (zero_le_one.trans hk) hk' (earlier hz hs)

theorem growing {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hd : Depth p d)
    (h : Ready p (a+1) ((a+1)*(block a+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff (block a) M ≤ K)
    (hz : Data extra (s-1) (block a) s M)
    (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A (family (block a) s extra) v a₀ K i ≤ U)
    (hm : m ≤ s) :
    A (family (block a) s extra) v a₀ K m ≤
      (((block a:ℝ)+1)*U+1) * exp (m*rate p R (block a) s K) := by
  have big := (Family.room (by nlinarith : 46 ≤ (a+1)*(block a+46)) h hd).2
  have hL : a ≤ block a := by unfold block; omega
  have h₁ : a+2 ≤ (a+1)*(block a+46) := by nlinarith
  have h₂ : block a+1 ≤ d := by nlinarith
  have h₃ : (a+2)*(1000*(a+1)) ≤ d := by
    nlinarith [Nat.mul_le_mul_left (a+1) h₁]
  have he := enough hp.two_le hR h₃
  refine iterate _ v a₀ K hk hC (by omega) he h₂ hU init hm ?_
  intro i hi hs
  exact growing_record extra (i+1) hp ha ha' hc hR
    (le_trans hd (by exact_mod_cast hi : (d:ℝ) ≤ i)) h
    (hv _) (hv _) (hv _) (zero_le_one.trans hk) hk' (earlier hz hs)

end Lumen.Delayed
end
