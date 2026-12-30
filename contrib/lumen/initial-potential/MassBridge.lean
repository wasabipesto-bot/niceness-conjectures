import InitialAverage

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
variable (extra : Extras p R) (v : ℕ → ℕ)

theorem fixed_bridge (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hd : Depth p d) (hu : Short p d) (hds : d ≤ s)
    (h : Ready p 1 (9*(800+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ log p / 100) (hC : Taylor.coeff 800 M ≤ K)
    (hz : Data extra (s-1) 800 s M) (he : Compatible extra 800 M) :
    total p R v a₀ d - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hx : R^2 ≤ (p^8)^2 := by
    rw [← pow_mul]
    exact hR.trans (Nat.pow_le_pow_right hp.pos (by decide))
  have hr : R ≤ p^8 := le_of_not_gt fun e =>
    hx.not_gt (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide))
  obtain ⟨hl,hn⟩ := Family.room (by decide) h hd
  have hw := Narrow.fixed_windows hp.two_le hr
  exact Tail.fixed_remaining extra v hp ha ha' hc hR hd hds h hv hk hk' hC hz
    (for_tail extra v a₀ he hc hw (by decide) hz (zero_le_one.trans hk) hk' hC
      (by norm_num at hl; linarith) hu (by omega) hds)

theorem growing_bridge {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hd : Depth p d) (hu : Short p d) (hds : d ≤ s)
    (h : Ready p (a+1) ((a+1)*(block a+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ log p / 100) (hC : Taylor.coeff (block a) M ≤ K)
    (hz : Data extra (s-1) (block a) s M) (he : Compatible extra (block a) M) :
    total p R v a₀ d - 1/(4*(p:ℝ)) ≤ total p R v a₀ s := by
  have hl := (Tail.room (by omega) h).1
  have hn := (Tail.ample h hd).2
  have hw := Narrow.growing_windows hp.two_le hR
  exact Tail.growing_remaining extra v hp ha ha' hc hR hd hds h hv hk hk' hC hz
    (for_tail extra v a₀ he hc hw (by unfold block; omega) hz (zero_le_one.trans hk) hk' hC
      (by linarith) hu hn hds)

end Lumen.Initial
end
