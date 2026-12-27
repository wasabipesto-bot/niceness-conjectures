import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   Local interval margins and the deterministic incidence argument. -/
namespace Lumen.Full
open Finset

noncomputable def cutoff (a : ℝ) : ℝ := 3/10 * (1 + 1/a) + 1/100

noncomputable def freq (a : ℝ) : ℝ := 1 + a - 2*a*cutoff a

theorem margins (a : ℝ) (ha : 2/3 ≤ a) (hu : a ≤ 1) :
    1/2 < a * cutoff a ∧ 1/2 < cutoff a ∧ cutoff a < 1 ∧
    freq a = 2/5 + 19/50*a ∧ 13/20 < freq a ∧
    freq a / a = 1 + 1/a - 2*cutoff a := by
  have hp : 0 < a := by linarith
  have h : a * cutoff a = 31/100*a + 3/10 := by
    unfold cutoff
    field_simp
    ring
  have hf : freq a = 2/5 + 19/50*a := by
    unfold freq
    linarith
  refine ⟨by linarith, ?_, ?_, hf, by linarith, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · unfold freq
    field_simp
    ring

/-- Worst two forbidden marginal counts, in units of the radix. -/
theorem growth (a w : ℝ) (ha : 2/3 ≤ a) (hu : a ≤ 1) (hw : cutoff a ≤ w) :
    13/2000 < w * freq a - (3/10 * freq a + 3/10 * (freq a / a)) := by
  have hf := (margins a ha hu).2.2.2.2.1
  have hd : cutoff a * freq a - (3/10 * freq a + 3/10 * (freq a / a)) =
      freq a / 100 := by
    unfold cutoff
    ring
  linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ freq a by linarith)]

theorem initial_margin :
    (19:ℝ)/50 * (((199:ℝ)/200)^2 - (1/2:ℝ)^2 +
                 ((199:ℝ)/200)^3 - (1/2:ℝ)^3) - 2*(3/10) > 8/1000 := by
  norm_num

/-- With w the row count per key and v its number of compatible columns,
    find one key large on both sides. Products avoid rounding losses. -/
theorem incidence {ι : Type*} (s : Finset ι) (w v : ι → ℕ)
    (D U L M : ℕ) (hU : 0 < U) (hL : 0 < L) (hM : 0 < M)
    (hkeys : s.card ≤ D) (hw : ∑ i ∈ s, w i ≤ U) (hv : ∀ i ∈ s, v i ≤ M)
    (hpairs : M*L ≤ ∑ i ∈ s, w i * v i) :
    ∃ i ∈ s, L ≤ 2*D*w i ∧ M*L ≤ 2*U*v i := by
  have hn : s.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc, sum_empty] at hpairs
    exact (Nat.not_le.mpr (Nat.mul_pos hM hL)) hpairs
  by_contra he
  have hi (i : ι) (h : i ∈ s) :
      2*D*U*(w i*v i) < U*M*L + D*M*L*w i := by
    by_cases hsmall : 2*D*w i < L
    · have ha := Nat.mul_le_mul_left (2*D*U*w i) (hv i h)
      have hb := Nat.mul_lt_mul_of_pos_left hsmall (Nat.mul_pos hU hM)
      linarith [Nat.zero_le (D*M*L*w i)]
    · have ha : 2*U*v i < M*L := by
        by_contra hf
        exact he ⟨i,h,by omega,by omega⟩
      have hb := Nat.mul_le_mul_left (D*w i) ha.le
      have hc := Nat.mul_pos (Nat.mul_pos hU hM) hL
      linarith
  have hh := sum_lt_sum_of_nonempty hn hi
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hh
  have h1 := Nat.mul_le_mul_left (2*D*U) hpairs
  have h2 := Nat.mul_le_mul_right (U*M*L) hkeys
  have h3 := Nat.mul_le_mul_left (D*M*L) hw
  linarith

end Lumen.Full
