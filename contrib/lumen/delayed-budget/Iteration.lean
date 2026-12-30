import Recurrence

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable (Z : Tests p R n s) (v : ℕ → ℕ) (a₀ : ℕ) (K : ℝ)

/-- The bank holds at most n previous differences. -/
theorem start (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A Z v a₀ K i ≤ U)
    (i : ℕ) (hi : i ≤ d) :
    A Z v a₀ K i + Offset.bank (B Z v a₀ K) (n+1) i + 1 ≤ ((n:ℝ)+1)*U+1 := by
  have hx (k : ℕ) (hk : k ≤ d) : A Z v a₀ K k ≤ U := by
    cases k with
    | zero => simpa [A,level] using hU
    | succ k => exact init _ (by omega) hk
  let l := i+1-(n+1)
  have hl : l ≤ i := by unfold l; omega
  have hn : i-l ≤ n := by unfold l; omega
  have eq := sum_range_add (B Z v a₀ K) l (i-l)
  rw [Nat.add_sub_of_le hl] at eq
  have hb : Offset.bank (B Z v a₀ K) (n+1) i ≤ (n:ℝ)*U := by
    unfold Offset.bank
    rw [eq,add_sub_cancel_left]
    refine le_trans (sum_le_sum (g:=fun _ => U) ?_) ?_
    · intro k hk
      have := mem_range.mp hk
      exact (B_le Z v a₀ K _).trans (hx _ (by omega))
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hU
  linarith only [hb,hx i hi]

theorem iterate (hK : 1 ≤ K) (hC : Taylor.coeff n M ≤ K)
    (hN : 0 < N) (hp : (2*(p*R))^N ≤ p^d) (hd : n+1 ≤ d)
    (hU : 0 ≤ U) (init : ∀ i, 1 ≤ i → i ≤ d → A Z v a₀ K i ≤ U)
    (hm : m ≤ s) (steps : ∀ i, d ≤ i → i < s →
      Step Z i (v (i+1)) (v i) (v (i-n)) a₀ N (temp p R s K (i+1)) M) :
    A Z v a₀ K m ≤ (((n:ℝ)+1)*U+1) * exp (m*rate p R n s K) := by
  refine Offset.delayed (A Z v a₀ K) (B Z v a₀ K) (by omega : 1 ≤ n+1) hd
    (B_nonneg Z v a₀ K (zero_le_one.trans hK))
    (le_trans (by positivity) (covers p R n s hK)) (by positivity)
    (start Z v a₀ K hU init) ?_
  intro i hi h
  have lt := h.trans_le hm
  rw [show i+1-(n+1) = i-n by omega]
  exact eight Z v a₀ K hK hC hN (hp.trans (Nat.pow_le_pow_right (NeZero.pos p) hi))
    (hd.trans hi) lt (steps i hi lt)

end Lumen.Delayed
end
