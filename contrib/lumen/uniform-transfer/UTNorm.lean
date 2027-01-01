import UTSum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

theorem next_mass (b n i : ℕ) :
    normalizer b n (i+1) = factor b n i * normalizer b n i := by
  rw [normalizer,normalizer,factor,choices,show 2*(i+1) = 2*i+1+1 by omega,
    Nat.descFactorial_succ,Nat.descFactorial_succ,← Nat.sub_sub,pow_succ,pow_succ]
  push_cast
  ring

theorem lower (hb : 2 ≤ b) (hn : 3*b ≤ 4*n) (hdb : d ≤ b/10) :
    0 < normalizer b n d :=
  lt_of_lt_of_le (by positivity) (normalizer_lower hb hn hdb)

theorem normalize {x y : ℝ} (hb : 2 ≤ b) (hn : 3*b ≤ 4*n) (hi : 0 < i) (hib : i ≤ b/10)
    (h : |x - factor b n (i-1) * y| ≤ 4^i * Redraw.cost b i γ) :
    |x / normalizer b n i - y / normalizer b n (i-1)| ≤ C * ratio b γ ^ i := by
  have hp := lower hb hn hib
  have hp' := lower hb hn (show i-1 ≤ b/10 by omega)
  have he := next_mass b n (i-1)
  rw [Nat.sub_add_cancel hi] at he
  have heq : y / normalizer b n (i-1) = (factor b n (i-1) * y) / normalizer b n i := by
    rw [div_eq_div_iff hp'.ne' hp.ne',he]
    ring
  rw [heq,← sub_div,abs_div,abs_of_pos hp,← cost_eq]
  have h0 := (abs_nonneg _).trans h
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  refine (div_le_div_of_nonneg_left h0 (by positivity) (normalizer_lower hb hn hib)).trans_eq ?_
  rw [one_div,div_inv_eq_mul]

theorem relative [NeZero b] (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) (hn : 3*b ≤ 4*(#Z)) :
    |prob b i Z N ξ / normalizer b (#Z) i -
      prob b (i-1) Z N ξ / normalizer b (#Z) (i-1)| ≤ C * ratio b γ ^ i :=
  normalize hb hn ((Nat.ceil_pos.mpr (by positivity)).trans_le hi) (hid.trans hdb)
    (CleanStep.step hb hc hγ hgap hi hid hdb hN ξ hz)

end Lumen.UniformTransfer
end
