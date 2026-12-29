import DepthStep

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Average
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Real (exp)
open scoped BigOperators Classical

variable {p R i j k n m s r c c' c₀ a₀ : ℕ} [NeZero p] [NeZero R]
variable {t M K : ℝ}

open Lumen.Indexed (Extras family)

omit [NeZero p] in
/-- The C4.48 schedule meets the explicit Taylor requirement. -/
theorem schedule {b : ℕ} (hp : 8 ≤ p) (hb : 0 < b) (hs : s ≤ b)
    (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100)
    (hM : ((n+1:ℝ)*Taylor.stepSize n M)^2 ≤ p) (u : ℕ) :
    Taylor.Small p n (temperature p b s u K) M := by
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  apply Taylor.temperature (by exact_mod_cast hp) _ hM
  refine (pow_le_pow_left₀ (abs_nonneg _) (schedule_ok hb hs hk hk') 3).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_trans _ (Real.exp_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ) < p)).le
  rw [Real.exp_le_exp]
  norm_num
  linarith

omit [NeZero p] in
theorem budget {N L : ℕ} (hp : 0 < p) (h : Ready p N L)
    (hN : 1 ≤ N) (hL : n+1 ≤ L) : 20*(2*(n+1)) ≤ 3*p := by
  have hp' := Real.log_le_sub_one_of_pos (by exact_mod_cast hp : 0 < (p:ℝ))
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hy : (n:ℝ)+1 ≤ L := by exact_mod_cast hL
  unfold Ready at h
  have hz : (40:ℝ)*((n:ℝ)+1) ≤ 3*p := by
    nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) L)]
  rw [← mul_assoc]
  exact_mod_cast hz

/-- Remaining per-step requirements on the extras, end depth and charge coefficient. -/
structure Data (extra : Extras p R) (i n s : ℕ) (M : ℝ) : Prop where
  stop : 8*s ≤ p*R
  live : i < s
  size : 4 ≤ M
  more : ∀ a, Indexed.Ready (extra a) n i M
  scale : ((n+1:ℝ)*Taylor.stepSize n M)^2 ≤ p

theorem fixed_record (extra : Extras p R) (u : ℕ) (hp : p.Prime)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hd : Depth p i) (h : Ready p 1 (9*(800+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (h₀ : R^(i-800)*c₀ ≡ 1 [MOD p^(i-800)]) (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100)
    (hz : Data extra i 800 s M) :
    Step (family 800 s extra) i c c' c₀ a₀ 1000 (temperature p (p*R) s u K) M := by
  have hh := budget (n:=800) hp.pos h le_rfl (by decide)
  have hx : R^2 ≤ (p^8)^2 := by
    rw [← pow_mul]
    exact hR.trans (Nat.pow_le_pow_right hp.pos (by decide))
  have hw := Narrow.fixed_windows hp.two_le (show R ≤ p^8 from le_of_not_gt fun e => hx.not_gt (pow_lt_pow_left₀ e (Nat.zero_le _) (by decide)))
  have hs := hz.stop
  have hi := hz.live
  exact fixed extra u hp (by omega) ha ha' hc hR (by omega) (by omega) hd h hv hv' h₀ hk hk'
    ⟨⟨8,80,hw⟩,by decide,hh,by omega,hi,hz.size,hz.more,
      schedule (by omega) (Nat.mul_pos hp.pos (NeZero.pos R)) (by omega) hk hk' hz.scale u⟩

theorem growing_record {A : ℕ} (extra : Extras p R) (u : ℕ) (hp : p.Prime)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hd : Depth p i) (h : Ready p (A+1) ((A+1)*(block A+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (h₀ : R^(i-block A)*c₀ ≡ 1 [MOD p^(i-block A)]) (hk : 0 ≤ K)
    (hk' : K ≤ Real.log p / 100) (hz : Data extra i (block A) s M) :
    Step (family (block A) s extra) i c c' c₀ a₀ (1000*(A+1))
      (temperature p (p*R) s u K) M := by
  have hh := budget (n:=block A) hp.pos h (by omega) (by nlinarith)
  have hn : 1 ≤ block A := by unfold block; omega
  have hs := hz.stop
  have hi := hz.live
  exact growing_step extra u hp (by omega) ha ha' hc hR (by omega) (by omega) hd h hv hv' h₀ hk hk'
    ⟨⟨_,_,Narrow.growing_windows hp.two_le hR⟩,hn,hh,by omega,hi,hz.size,hz.more,
      schedule (by omega) (Nat.mul_pos hp.pos (NeZero.pos R)) (by omega) hk hk' hz.scale u⟩

end Lumen.Average
end
