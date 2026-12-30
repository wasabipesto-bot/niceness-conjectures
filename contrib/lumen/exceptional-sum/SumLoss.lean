import OriginalLoss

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

def loss (p R n s : ℕ) (K U : ℝ) :=
  (((n:ℝ)+1)*U+1)*exp (s*rate p R n s K) / exp (floorTemp p / 10) + 1/((p:ℝ)*(p*R))

theorem telescope (f : ℕ → ℝ) (L : ℝ) (h : d ≤ s)
    (step : ∀ i, d ≤ i → i < s → f i - L ≤ f (i+1)) :
    f d - (↑(s-d):ℝ)*L ≤ f s := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := ih fun j hj hj' => step _ hj (by omega)
    rw [show i+1-d = i-d+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [prev,step i hi (by omega)]

theorem sum_loss {a : ℕ} (extra : Extras p R) (v : ℕ → ℕ) (a₀ : ℕ)
    (hp : 2 ≤ p) (hr : R ≤ p^a) (hN : 0 < N) (hd : (a+3)*N ≤ d)
    (hn : n+1 ≤ d) (hds : d ≤ s) (hk : 1 ≤ K) (hU : 0 ≤ U)
    (bound : ∀ j, j ≤ s → A (family n s extra) v a₀ K j ≤
      (((n:ℝ)+1)*U+1)*exp (j*rate p R n s K))
    (step : ∀ i, d ≤ i → i < s → Drop p R v a₀ n i N) :
    total p R v a₀ d - (↑(s-d):ℝ)*loss p R n s K U ≤ total p R v a₀ s := by
  refine telescope _ _ hds ?_
  intro i hi hs
  obtain ⟨E,_,he,hm⟩ := step i hi hs
  have hE := small hp (NeZero.pos R) hr hN (hd.trans hi) he
  have hrate := le_trans (by positivity) (covers p R n s hk)
  have hj : i-n ≤ s := by omega
  have ht := exceptional_le extra v a₀ K n (zero_le_one.trans hk) (by omega : 1 ≤ i-n) hj
  have hu := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hj : (↑(i-n):ℝ) ≤ s) hrate))
    (by positivity : 0 ≤ ((n:ℝ)+1)*U+1)
  have hb := ht.trans (div_le_div_of_nonneg_right ((bound _ hj).trans hu) (Real.exp_pos _).le)
  unfold loss
  linarith only [hb,hE,hm]

/-- Even after all s-d steps the two projection errors cost at most 1/(8p). -/
theorem projection_cost (h : 8*s ≤ p*R) :
    (↑(s-d):ℝ)*(1/((p:ℝ)*(p*R))) ≤ 1/(8*(p:ℝ)) := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have hx : (8:ℝ)*(↑(s-d):ℝ) ≤ (p:ℝ)*R := by
    exact_mod_cast (show 8*(s-d) ≤ p*R by omega)
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) p)]

end Lumen.Tail
end
