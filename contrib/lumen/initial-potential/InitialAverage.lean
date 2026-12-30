import DepthScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

theorem initial_weight (hl : 160 ≤ log p) (hd : Short p d) (hi : i ≤ d) (x : Path p R) :
    mass x (2*i) ≤ exp 1 := by
  obtain ⟨h,h'⟩ := scale hl hd
  exact (early_mass x h hi).trans (Real.exp_le_exp.mpr h')

theorem signed (Z : Tests p R n s) (x : Path p R)
    (hm : mass x (2*i) ≤ exp 1)
    (he : ∀ a, |t| * |dev (Z a) i x| ≤ 1) :
    mass x (2*i) * potential Z i t x ≤ exp 2 * Fintype.card (Slot p R n s) := by
  rw [potential,mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => exp 2) ?_) ?_
  · intro a _
    have ht : Family.sign t a.1 * dev (Z a.2) i x ≤ 1 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul,show |Family.sign t a.1| = |t| by unfold Family.sign; split <;> simp]
      exact he a.2
    apply le_trans (mul_le_mul hm (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le (Real.exp_pos _).le)
    rw [← Real.exp_add]
    norm_num
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable {l r : ℕ}
variable (extra : Extras p R) (v : ℕ → ℕ) (a₀ : ℕ)

theorem initial (h : Compatible extra n M) (hc : p.Coprime R)
    (hw : Narrow.Windows p R n l r) (hn : 1 ≤ n) (hz : Data extra (s-1) n s M)
    (hk : 0 ≤ K) (hk' : K ≤ log p/100) (hC : Taylor.coeff n M ≤ K)
    (hl : 160 ≤ log p) (hd : Short p d) (hnd : n+1 ≤ d) (hds : d ≤ s)
    (hj : 1 ≤ i) (hi : i ≤ d) :
    A (family n s extra) v a₀ K i ≤ exp 2 * Fintype.card (Slot p R n s) := by
  have hs := hz.stop
  have ht := schedule_ok (j:=i) (Nat.mul_pos (NeZero.pos p) (NeZero.pos R))
    (by omega : s ≤ p*R) hk hk'
  rw [A, level, ite_eq_right (by omega), nu]
  apply expect_le univ_nonempty
  intro a _
  let x := Adjacent.rootPath p R i 0 (v i) (a₀+p*a.val)
  apply signed _ x (initial_weight hl hd hi x)
  intro y
  exact (mul_le_mul_of_nonneg_left (uniform_dev extra h hc hw hn hz hC hnd hds hi x y)
    (abs_nonneg _)).trans (scale_dev hd hk hk' ht)

theorem for_tail (h : Compatible extra n M) (hc : p.Coprime R)
    (hw : Narrow.Windows p R n l r) (hn : 1 ≤ n) (hz : Data extra (s-1) n s M)
    (hk : 0 ≤ K) (hk' : K ≤ log p/100) (hC : Taylor.coeff n M ≤ K)
    (hl : 160 ≤ log p) (hd : Short p d) (hnd : n+1 ≤ d) (hds : d ≤ s)
    (i : ℕ) (hj : 1 ≤ i) (hi : i ≤ d) :
    A (family n s extra) v a₀ K i ≤ (p:ℝ)*Fintype.card (Slot p R n s) := by
  have hp := NeZero.pos p
  refine (initial extra v a₀ h hc hw hn hz hk hk' hC hl hd hnd hds hj hi).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < p)).mp (by linarith)

end Lumen.Initial
end
