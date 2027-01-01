import UTRecord
import Mathlib.Data.Nat.Digits.Lemmas

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

def headBlock (b x s k : ℕ) :=
  (Nat.digits b ((x*b^s)^k)).reverse.take s

theorem length_power (hb : 1 < b) (hk : 0 < k) (he : 2^k ≤ b)
    (hx : b^s ≤ 2*x) (hx' : x < b^s) :
    (Nat.digits b ((x*b^s)^k)).length = 2*s*k := by
  have hu : x*b^s < b^(2*s) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx' (by positivity)
  have hl : b^(2*s) ≤ 2*(x*b^s) := by
    rw [two_mul,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ hx
  refine le_antisymm ((Nat.digits_length_le_iff hb _).mpr ?_) ?_
  · rw [pow_mul]
    exact Nat.pow_lt_pow_left hu hk.ne'
  have hf := Nat.pow_le_pow_left hl k
  rw [← pow_mul,mul_pow] at hf
  have h := (hf.trans (Nat.mul_le_mul_right _ he)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_base_pow_length_digits hb) (by positivity))
  rw [← pow_succ'] at h
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hb).mp h)

theorem head_size (hb : 1 < b) (hk : 0 < k) (he : 2^k ≤ b)
    (hx : b^s ≤ 2*x) (hx' : x < b^s) :
    (headBlock b x s k).length = s := by
  have hl := Nat.le_mul_of_pos_right (2*s) hk
  rw [headBlock,List.length_take,List.length_reverse,length_power hb hk he hx hx',min_eq_left]
  omega

theorem scale_power (hb : 1 < b) (x s k : ℕ) :
    ⌊(b:ℝ)^(2*s*k)*((x:ℝ)/b^s)^k⌋.toNat = (x*b^s)^k := by
  rw [pow_mul,← mul_pow,two_mul,pow_add,
    show (b:ℝ)^s*b^s*(x/b^s) = x*b^s by field_simp]
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_pow,Int.floor_natCast,Int.toNat_natCast]

theorem leading (hb : 1 < b) (hk : 0 < k) (he : 2^k ≤ b)
    (hx : b^s ≤ 2*x) (hx' : x < b^s) (hj : j < s) :
    ((headBlock b x s k)[j]'(by rw [head_size hb hk he hx hx']; exact hj) : ℤ) =
      letter b j (((x:ℝ)/b^s)^k) := by
  have hm := Nat.le_mul_of_pos_right (2*s) hk
  have hi : 2*s*k-1-j < 2*s*k := by omega
  have hf := place (by omega : 0 < b) (by positivity : 0 ≤ ((x:ℝ)/b^s)^k) hi
  rw [scale_power hb, show 2*s*k-1-(2*s*k-1-j) = j by omega,
    ← Nat.getD_digits _ _ hb,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_power hb hk he hx hx']; exact hi),Option.getD_some] at hf
  simp only [headBlock,List.getElem_take,List.getElem_reverse]
  convert hf using 1
  simp [length_power hb hk he hx hx']

end Lumen.GridRows
end
