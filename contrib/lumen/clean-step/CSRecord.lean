import CSMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

variable [NeZero b]

theorem at_split (hz : Z ⊆ range b) (hn : 0 < N) (hm : 0 < m) (hmi : m ≤ i) (ξ : ℝ) :
    Redraw.delta b m ((b:ℝ)^(i-m)) N ξ (fun k => readPair b (i-m) (headPair k))
      (readPair b m) (Redraw.clean (forbidden b Z)) =
    ((prob b i Z N ξ - factor b (#Z) (i-1) * prob b (i-1) Z N ξ : ℝ) : ℂ) := by
  cases m with
  | zero => omega
  | succ a =>
    have he := equal_gap hz hn (i-(a+1)) a ξ
    rw [show i-(a+1)+(a+1) = i by omega,show i-(a+1)+a = i-1 by omega] at he
    exact he

/-- One-step C4.37 bound with an explicit extension factor, valid also for small alphabets. -/
theorem step (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) :
    |prob b i Z N ξ - factor b (#Z) (i-1) * prob b (i-1) Z N ξ| ≤
      4^i * Redraw.cost b i γ := by
  have hm := (split_gap hγ hgap hi).1
  have hmi : splitIndex c i ≤ i := by
    have he : c ≤ 1 := by linarith only [hγ,(lt_min_iff.mp hgap).2]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) he)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hw := Redraw.paired hb hc hγ hgap hi hid hdb hN ξ (forbidden b Z)
    (fun k => readPair b (i-splitIndex c i) (headPair k)) (readPair b (splitIndex c i))
  rw [level,at_split hz hn hm hmi,Complex.norm_real,Real.norm_eq_abs] at hw
  exact hw

end Lumen.CleanStep
end
