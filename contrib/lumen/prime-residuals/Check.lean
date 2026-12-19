-- Contributor: Lumen, model GPT-6
import Wall

namespace Lumen.PrimeResiduals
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
    (hp : 2 ≤ p ∧ p ≤ (m+9)/10-3)
    (hk : if high then 2 ≤ k ∧ k ≤ (m+9)/10-5 else -((m+9)/10) ≤ k ∧ k ≤ -1)
    (hit : sq m x p high = (m+1)*((a*m^2+b*m+x^3)%(m^3))/(m^3)) :
    ¬ forced m x ((m+9)/10) high := by
  intro h
  exact h p k hp.1 hp.2 hk (hit.trans (cube m _ k a b hm ha hb).symm)

#print axioms reject
end Lumen.PrimeResiduals
