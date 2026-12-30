import MassSteps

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

theorem fixed_mass (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hd : Depth p d) (hds : d ≤ s)
    (h : Ready p 1 (9*(800+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff 800 M ≤ K)
    (hz : Data extra (s-1) 800 s M)
    (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A (family 800 s extra) v a₀ K i ≤ U) :
    total p R v a₀ d - (↑(s-d):ℝ)*loss p R 800 s K U ≤ total p R v a₀ s := by
  have big := (Family.room (by decide) h hd).2
  have hx : R^2 ≤ (p^8)^2 := by
    rw [← pow_mul]
    exact hR.trans (Nat.pow_le_pow_right hp.pos (by decide))
  have hr : R ≤ p^8 := le_of_not_gt fun e =>
    hx.not_gt (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide))
  refine sum_loss (N:=1000) extra v a₀ hp.two_le hr (by decide) (by omega) (by omega)
    hds hk hU ?_ (fun i => fixed_drop (i:=i) v hp ha ha' hc hR hd h hv hz.stop)
  intro j hj
  rw [show (↑(800:ℕ):ℝ)+1 = 801 by norm_num]
  exact Delayed.fixed extra v hp ha ha' hc hR hd h hv hk hk' hC hz hU init hj

theorem growing_mass {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hd : Depth p d) (hds : d ≤ s)
    (h : Ready p (a+1) ((a+1)*(block a+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hk : 1 ≤ K) (hk' : K ≤ Real.log p / 100) (hC : Taylor.coeff (block a) M ≤ K)
    (hz : Data extra (s-1) (block a) s M)
    (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A (family (block a) s extra) v a₀ K i ≤ U) :
    total p R v a₀ d - (↑(s-d):ℝ)*loss p R (block a) s K U ≤ total p R v a₀ s := by
  obtain ⟨h₁,h₂⟩ := ample h hd
  exact sum_loss extra v a₀ hp.two_le hR (by omega) h₁ h₂ hds hk hU
    (fun _ hj => Delayed.growing extra v hp ha ha' hc hR hd h hv hk hk' hC hz hU init hj)
    (fun i => growing_drop (i:=i) v hp ha ha' hc hR hd h hv hz.stop)

end Lumen.Tail
end
