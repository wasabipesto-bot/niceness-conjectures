import TotalCost

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable (extra : Extras p R) (v : ℕ → ℕ)

theorem fixed_remaining (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hd : Depth p d) (hds : d ≤ s)
    (h : Ready p 1 (9*(800+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff 800 M ≤ K)
    (hz : Data extra (s-1) 800 s M)
    (init : ∀ i, 1 ≤ i → i ≤ d → A (family 800 s extra) v a₀ K i ≤
      (p:ℝ)*Fintype.card (Slot p R 800 s)) :
    total p R v a₀ d - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hu : 0 ≤ (p:ℝ)*Fintype.card (Slot p R 800 s) := by positivity
  have hm := fixed_mass extra v hp ha ha' hc hR hd hds h hv hk hk' hC hz hu init
  refine le_trans (sub_le_sub_left ?_ _) hm
  have hx : R^2 ≤ (p^8)^2 := by
    rw [← pow_mul]
    exact hR.trans (Nat.pow_le_pow_right hp.pos (by decide))
  have hr : R ≤ p^8 := le_of_not_gt fun e =>
    hx.not_gt (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide))
  have h₅ := (inputs (n:=800) hp (by decide) le_rfl (by decide) h hd).1
  exact cost h₅ hr hz.stop le_rfl h (zero_le_one.trans hk) hk' le_rfl

theorem growing_remaining {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hd : Depth p d) (hds : d ≤ s)
    (h : Ready p (a+1) ((a+1)*(block a+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff (block a) M ≤ K)
    (hz : Data extra (s-1) (block a) s M)
    (init : ∀ i, 1 ≤ i → i ≤ d → A (family (block a) s extra) v a₀ K i ≤
      (p:ℝ)*Fintype.card (Slot p R (block a) s)) :
    total p R v a₀ d - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hu : 0 ≤ (p:ℝ)*Fintype.card (Slot p R (block a) s) := by positivity
  have hm := growing_mass extra v hp ha ha' hc hR hd hds h hv hk hk' hC hz hu init
  refine le_trans (sub_le_sub_left ?_ _) hm
  have h₅ := (inputs (n:=block a) hp (by nlinarith) (by omega) (by nlinarith) h hd).1
  exact cost h₅ hR hz.stop (by omega) h (zero_le_one.trans hk) hk' le_rfl

end Lumen.Tail
end
