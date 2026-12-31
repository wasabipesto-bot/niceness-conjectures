import EPLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

def normalizer (b n d : ℕ) : ℝ := (n.descFactorial (2*d):ℝ) / (b:ℝ)^(2*d)

theorem factors (hn : 3*b ≤ 4*n) (hk : 5*k ≤ b) :
    b^k ≤ 2^k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : b ≤ 2*(n-k) := by omega
    rw [pow_succ,pow_succ,Nat.descFactorial_succ]
    exact (Nat.mul_le_mul (ih (by omega)) h0).trans_eq (by ring)

theorem normalizer_lower (hb : 2 ≤ b) (hn : 3*b ≤ 4*n) (hdb : d ≤ b/10) :
    1/(4:ℝ)^d ≤ normalizer b n d := by
  have hp : 0 < b := by omega
  have h : (b:ℝ)^(2*d) ≤ (2:ℝ)^(2*d)*n.descFactorial (2*d) := by
    exact_mod_cast factors (k:=2*d) hn (by omega)
  rw [normalizer,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (n.descFactorial (2*d):ℝ)]
  rwa [pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num] at h

theorem normalized_loss (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : 2*(d:ℝ) ≤ s) (ξ : ℝ)
    (hn : 3*b ≤ 4*n) (A : ℝ → Prop) :
    |chance N ξ A / normalizer b n d -
      chance N ξ (fun t => A t ∧ stable b d s t) / normalizer b n d| ≤
      9*π^2 * (4/(b:ℝ)^(γ/2))^d := by
  have hp : 0 < b := by omega
  have h := normalizer_lower hb hn hdb
  have hn' : 0 < normalizer b n d := lt_of_lt_of_le (by positivity) h
  rw [← sub_div,abs_div,abs_of_pos hn']
  refine (div_le_div_of_nonneg_right (event_loss hb hc hγ hgap hd hdb hN hs ξ A) hn'.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans_eq ?_
  rw [one_div,div_inv_eq_mul,rpow_neg (Nat.cast_nonneg _),div_pow,← rpow_mul_natCast (Nat.cast_nonneg b),
    show γ/2*(d:ℝ) = γ*d/2 by ring]
  ring

end Lumen.Endpoint
end
