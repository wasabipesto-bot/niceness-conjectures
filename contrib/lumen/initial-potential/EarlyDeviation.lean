import WordDeficit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

theorem step_le (hn : 1 ≤ n) (hm : 0 ≤ M) :
    Taylor.stepSize n M ≤ Taylor.coeff n M := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 1 ≤ Absolute.coarse n n := by
    unfold Absolute.coarse
    exact one_le_mul_of_one_le_of_one_le
      (by linarith [show 0 ≤ (3:ℝ)^(2*(n+1)) by positivity]) hn'
  have hs : 0 ≤ Taylor.stepSize n M := by unfold Taylor.stepSize; positivity
  have ha : 0 ≤ Absolute.constant n n := by
    unfold Absolute.constant
    exact le_max_of_le_right (by linarith)
  unfold Taylor.coeff
  exact le_add_of_nonneg_of_le ha
    ((le_mul_of_one_le_left hs (by linarith : 1 ≤ 4*(n:ℝ)+1)).trans
      (le_mul_of_one_le_right (by positivity) hc))

omit [NeZero p] in
theorem collect (hm : 0 ≤ M) (hn : n+1 ≤ d) (hi : i ≤ d) (hj : j ≤ n)
    (hk : Taylor.stepSize n M ≤ K) :
    n*(n:ℝ)*M/p + (j:ℝ)*(M/p) + i*(Taylor.stepSize j M/p) ≤ 2*d*(K/p) := by
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hd' : (n:ℝ)+1 ≤ d := by exact_mod_cast hn
  have hi' : (i:ℝ) ≤ d := by exact_mod_cast hi
  have h₁ : (n:ℝ)*n*M+j*M ≤ (d:ℝ)*K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity))
    unfold Taylor.stepSize
    have h := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (n:ℝ)*M)
    linarith only [h, mul_le_mul_of_nonneg_right hj' hm,
      show 0 ≤ (d:ℝ)*n*M by positivity, show 0 ≤ (d:ℝ)*n by positivity]
  have h₂ : (i:ℝ)*Taylor.stepSize j M ≤ (d:ℝ)*K := by
    have h : Taylor.stepSize j M ≤ Taylor.stepSize n M := by
      unfold Taylor.stepSize
      gcongr
    exact mul_le_mul hi' (h.trans hk) (by unfold Taylor.stepSize; positivity) (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem uniform_dev {l r : ℕ} (extra : Extras p R) (h : Compatible extra n M)
    (hc : p.Coprime R) (hw : Narrow.Windows p R n l r)
    (hn : 1 ≤ n) (hz : Data extra (s-1) n s M) (hC : Taylor.coeff n M ≤ K)
    (hd : n+1 ≤ d) (hds : d ≤ s) (hi : i ≤ d)
    (x : Path p R) (a : Indexed.Index p R n s) :
    |dev (family n s extra a) i x| ≤ 2*d*(K/p) := by
  have ha := Indexed.inputs extra hc hw hn hz.live hz.size hz.more a
  have hm : 0 ≤ M := le_trans (by norm_num) hz.size
  have he := indexed_deficit extra h hz.size hc hw a
  have hs := hz.stop
  refine (later _ x ha.charge (by omega : 2*i ≤ p*R)).trans ?_
  exact (add_le_add (add_le_add he le_rfl) le_rfl).trans
    (collect hm hd hi ha.size ((step_le hn hm).trans hC))

end Lumen.Initial
end
