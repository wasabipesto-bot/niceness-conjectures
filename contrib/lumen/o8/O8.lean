-- Contributor: Lumen, model GPT-6
-- Verifier adapted from Check.lean in 3179557 (#106).
import Wall

namespace Lumen.O8
open Lumen.Wall

set_option maxHeartbeats 1800000

theorem twice_choose (k : ℤ) : 2*(k*(k-1)/2) = k*(k-1) := by
  have h : 2 ∣ k*(k-1) := by
    rcases (show 2 ∣ k ∨ 2 ∣ k-1 by omega) with hd|hd
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right hd _
  omega

/-- Truncation toward zero and Euclidean division both give suitable
    representatives for b. Only the last remainder must be Euclidean. -/
theorem cube (m X k a b : ℤ) (hm : 0 < m)
    (ha : a ≡ X*(k*(k-1)/2) [ZMOD m])
    (hb : b ≡ X*k [ZMOD m^2]) :
    digit m X k = (m+1)*((a*m^2+b*m+X)%(m^3))/(m^3) := by
  let w := a*m^2+b*m+X
  obtain ⟨u,hu⟩ := ha.dvd
  obtain ⟨v,hv⟩ := hb.dvd
  have hp : phase m X k = 2*w+scale m*(u+v) := by
    unfold phase scale w
    linear_combination 2*m^2*hu+2*m*hv-m^2*X*twice_choose k
  have hpos : 0 < m^3 := pow_pos hm _
  have h0 := Int.emod_nonneg w hpos.ne'
  have h1 := Int.emod_lt_of_pos w hpos
  have h2 : 2*w = 2*(w%m^3)+scale m*(w/m^3) := by
    unfold scale
    linear_combination -2*Int.emod_add_mul_ediv w (m^3)
  rw [digit_eq _ _ _ hm, hp, Int.add_mul_emod_self_left, h2, Int.add_mul_emod_self_left]
  unfold scale
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ 2*(w%m^3)) (by omega : 2*(w%m^3) < 2*m^3)]
  rw [show (m+1)*(2*(w%m^3)) = 2*((m+1)*(w%m^3)) by ring,
      Int.mul_ediv_mul_of_pos _ _ (by decide : (0:ℤ) < 2)]

/-- A direct verifier for both forced windows, with square labels
    in the form stated in XII5 Lemma 1. -/
def sq (m x p : ℤ) (high : Bool) : ℤ :=
  let s := x^2%m
  let B := x^2/m
  let n := (if high then B+(p-1)*s else (p+1)*s-B-1)%m
  n + if (if high then m-s else s) ≤ n then 1 else 0

def forced (m x E : ℤ) (high : Bool) : Prop :=
  ∀ p k : ℤ, 2 ≤ p → p ≤ E-3 →
    (if high then 2 ≤ k ∧ k ≤ E-5 else -E ≤ k ∧ k ≤ -1) →
    sq m x p high ≠ digit m (x^3) k

theorem reject (m x p k a b : ℤ) (high : Bool) (hm : 0 < m)
    (ha : a ≡ x^3*(k*(k-1)/2) [ZMOD m])
    (hb : b ≡ x^3*k [ZMOD m^2])
    (hp : 2 ≤ p ∧ p ≤ (2997*(m/8)+4999)/5000-3)
    (hk : if high then 2 ≤ k ∧ k ≤ (2997*(m/8)+4999)/5000-5 else -((2997*(m/8)+4999)/5000) ≤ k ∧ k ≤ -1)
    (hit : sq m x p high = (m+1)*((a*m^2+b*m+x^3)%(m^3))/(m^3)) :
    ¬ forced m x ((2997*(m/8)+4999)/5000) high := by
  intro h
  exact h p k hp.1 hp.2 hk (hit.trans (cube m _ k a b hm ha hb).symm)

#print axioms reject

theorem far_zero (T A r : ℤ) (h : 2*|A| ≤ T) (h' : r ≤ |A|) : far T A r := by
  intro z
  have hp : 0 ≤ T := by have := abs_nonneg A; omega
  rcases lt_trichotomy z 0 with hl|hl|hl
  · have he := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hp
    have := neg_le_abs (A+T*z)
    have := le_abs_self A
    omega
  · simpa [hl] using h'
  · have he := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hp
    have := le_abs_self (A+T*z)
    have := neg_le_abs A
    omega

theorem pos_abs (a b : ℤ) (ha : 0 ≤ a) : |a*b| = a*|b| := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonpos hb, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb), mul_neg]

/-- Both parities of the centre. No second end is assumed. -/
theorem reflect (m X Q A t s v e : ℤ)
    (hm : 15120000 ≤ m) (hq : 1 ≤ Q) (hu : Q ≤ 9) (ht : |t| ≤ 17)
    (hx : Q*X = m*(8*A)+8*t)
    (hw : 8*t*(s-1)+2*(8*A) = m*v) (hp : parity s Q 1 v)
    (he : 1 ≤ e) (hf : e ≤ 2) (ho : e%2 = s%2) :
    digit m X (left s Q 1 e) = digit m X (right s Q 1 e) ∨
    digit m X (left s Q 1 (e+16)) = digit m X (right s Q 1 (e+16)) := by
  have heven := even_halfTerm m Q 1 (8*A) (8*t) s v 8 (e+8) hp (Or.inl (by decide))
  refine criterion m X Q 1 m (8*A) (8*t) s v e (e+16) 8 (e+8)
    (by omega) (by simp) hx hw hp ho (by omega) (by omega) (by omega)
    (by omega) (by omega) (even_far _ _ _ _ heven ?_)
  have hm0 : 0 < m := by omega
  have ha := abs_nonneg t
  have h2 : 0 ≤ m^2 := (pow_pos hm0 2).le
  have hb : 0 ≤ 64*m^2*(e+8)*Q :=
    mul_nonneg (mul_nonneg (mul_nonneg (by decide) h2) (by omega)) (by omega)
  have hd : 0 ≤ 16*m*(m+1) :=
    mul_nonneg (mul_nonneg (by decide) hm0.le) (by omega)
  rw [show omegaNum m Q 1 (8*t) 8 (e+8) = 64*m^2*(e+8)*Q*t by unfold omegaNum; ring,
      show drift m 1 (8*t) = 16*m*(m+1)*t by unfold drift; ring,
      pos_abs _ _ hd]

  have hb' := pos_abs _ t hb
  apply far_zero
  · rw [hb']
    have hsmall : (e+8)*Q*|t| ≤ 1530 :=
      mul_le_mul (mul_le_mul (by omega : e+8 ≤ 10) hu (by omega) (by decide)) ht ha (by decide)
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left (show 64*((e+8)*Q*|t|) ≤ m by omega) h2]
  · rw [hb']
    have hh : 16*(m+1) ≤ 64*m*Q := by
      linarith only [hm,mul_le_mul_of_nonneg_left hq hm0.le]
    linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg (mul_nonneg hm0.le (show 0 ≤ e+8 by omega)) ha)]

#print axioms reflect
end Lumen.O8
