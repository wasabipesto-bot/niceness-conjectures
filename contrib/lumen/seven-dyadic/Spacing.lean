-- Contributor: Lumen, model GPT-6
import Wall

namespace Lumen.SevenDyadic
open Lumen.Wall
set_option maxHeartbeats 1500000

def Bad (T B d u : ℤ) : Prop :=
  (∃ v : ℤ, (∃ k : ℤ, v = u+d+T*(B*k)) ∧ (u/T)%B ≠ (v/T)%B)

theorem close {T B d u v : ℤ} (ht : 0 < T) (ha : Bad T B d u) (hb : Bad T B d v) :
    -|d| < u%T-v%T ∧ u%T-v%T < |d| := by
  obtain ⟨a,ea,na⟩ := ha
  obtain ⟨b,eb,nb⟩ := hb
  have hu := miss _ _ _ _ _ ht ea na
  have hv := miss _ _ _ _ _ ht eb nb
  have := Int.emod_nonneg u ht.ne'
  have := Int.emod_nonneg v ht.ne'
  have := Int.emod_lt_of_pos u ht
  have := Int.emod_lt_of_pos v ht
  have := le_abs_self d
  have := neg_le_abs d
  omega

theorem at_wall (m X q D N ζ τ k v : ℤ) (hm : m = D*N)
    (hx : q*X = m*ζ+τ) (hw : τ*(2*k+2*q*D-1)+2*ζ = N*v)
    (hne : digit m X k ≠ digit m X (k+2*q*D)) :
    Bad (scale m) (m+1) (2*drift m D τ) (raw m X k) := by
  have hp := pair_raw m X q D N ζ τ (2*k+2*q*D) v 2 hm hx hw (Or.inl (by rw [mul_assoc 2 q D]; omega)) (by rw [mul_assoc 2 q D]; omega)
  rw [show left (2*k+2*q*D) q D 2 = k by unfold left; omega,
      show right (2*k+2*q*D) q D 2 = k+2*q*D by unfold right; omega] at hp
  exact ⟨_,hp,hne⟩

/-- The two closest centres suffice. No room for three is required. -/
theorem short_residue (m Z k q H t P v : ℤ) (hm : 0 < m)
    (hP : 28*P = m) (hp : P%2 = 0) (ho : Z%2 = 1) (ht : 2 ∣ t)
    (hx : q*Z = m*H+t) (hw : t*(2*k+2*q-1)+2*H = 4*P*v)
    (h₁ : digit m (7*Z) k ≠ digit m (7*Z) (k+2*q))
    (h₂ : digit m (7*Z) (k+P) ≠ digit m (7*Z) (k+P+2*q)) :
    ∃ A : ℤ, A%2 = 1 ∧ (2*Z-m*A)%4 = 2 ∧
      m*|2*Z-m*A| < 112*(m+1)*|t| := by
  let T := scale m
  let a := raw m (7*Z) k
  let b := raw m (7*Z) (k+P)
  let A := 8*(b/T-a/T)-((m+1)*Z*(2*k+P-1)+2*Z)
  have hT : 0 < T := mul_pos (by decide) (pow_pos hm _)
  obtain ⟨j,hj⟩ := ht
  have hbad (l u : ℤ) (he : t*(2*l+2*q-1)+2*H = 4*P*u)
      (hne : digit m (7*Z) l ≠ digit m (7*Z) (l+2*q)) :
      Bad T (m+1) (2*drift m 1 (7*t)) (raw m (7*Z) l) := by
    apply at_wall m _ q 1 m (7*H) _ l u (by simp) (by linear_combination 7*hx)
    · linear_combination 7*he + u*hP
    · simpa using hne
  have hb : t*(2*(k+P)+2*q-1)+2*H = 4*P*(v+j) := by
    linear_combination hw + 2*P*hj
  have hclose := close hT (hbad _ _ hb h₂) (hbad _ _ hw h₁)
  have h : 8*(b-a) = T*((m+1)*Z*(2*k+P-1)+2*Z)+4*m^2*Z := by
    dsimp [a,b,T,raw,scale,phase]
    linear_combination 2*(m+1)*Z*(m^2*(2*k+P-1)+2*m)*hP
  have key : 2*m^2*(2*Z-m*A) = 8*(b%T-a%T) := by
    unfold A
    unfold T scale at *
    linear_combination -h - 8 * Int.emod_add_mul_ediv b (2*m^3) +
      8 * Int.emod_add_mul_ediv a (2*m^3)
  have odd : A%2 = 1 := by
    dsimp [A]
    rw [Int.sub_emod, Int.mul_emod 8, Int.add_emod _ (2*Z),
      Int.mul_emod _ (2*k+P-1), Int.mul_emod (m+1) Z,ho,Int.mul_emod 2 Z,ho]
    rw [show (m+1)%2=1 by omega, show (2*k+P-1)%2=1 by omega]
    simp
  refine ⟨A,odd,?_,?_⟩
  · rw [Int.sub_emod,Int.mul_emod m A]
    have hm4 : m%4 = 0 := by omega
    rw [hm4]; omega
  have ha : |2*drift m 1 (7*t)| = 28*(m+1)*m*|t| := by
    have h0 : 0 < 28*(m+1)*m := mul_pos (mul_pos (by decide) (by omega)) hm
    rw [show 2*drift m 1 (7*t) = 28*(m+1)*m*t by unfold drift; ring]
    rcases le_total 0 t with h'|h'
    · rw [abs_of_nonneg h',abs_of_nonneg (mul_nonneg h0.le h')]
    · rw [abs_of_nonpos h',abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0.le h'),mul_neg]
  rw [ha] at hclose
  change -_ < b%T-a%T ∧ b%T-a%T < _ at hclose
  apply Int.lt_of_mul_lt_mul_left _ hm.le
  rcases le_total 0 (2*Z-m*A) with h'|h'
  · rw [abs_of_nonneg h']
    linarith only [hclose.2,key]
  · rw [abs_of_nonpos h']
    linarith only [hclose.1,key]

/-- Exact order seven of the second difference rules out three misses. -/
theorem triple (m X k P d N : ℤ) (hm : 0 < m)
    (h₁ : Bad (scale m) (m+1) d (raw m X k))
    (h₂ : Bad (scale m) (m+1) d (raw m X (k+P)))
    (h₃ : Bad (scale m) (m+1) d (raw m X (k+2*P)))
    (hd : 14*|d| < scale m) (he : 7*(m+1)*X*P^2 = m*N) : 7 ∣ N := by
  have ht : 0 < scale m := mul_pos (by decide) (pow_pos hm _)
  let a := raw m X k
  let b := raw m X (k+P)
  let c := raw m X (k+2*P)
  let T := scale m
  have h0 : 7*(a-2*b+c) = T*N := by
    dsimp [a,b,c,T,raw,phase,scale]
    linear_combination 2*m^2*he
  have h1 : 7*(a%T-2*(b%T)+c%T) = T*(N-7*(a/T-2*(b/T)+c/T)) := by
    linear_combination h0 + 7*Int.emod_add_mul_ediv a T -
      14*Int.emod_add_mul_ediv b T + 7*Int.emod_add_mul_ediv c T
  have ha := close ht h₁ h₂
  have hc := close ht h₃ h₂
  change -_ < a%T-b%T ∧ a%T-b%T < _ at ha
  change -_ < c%T-b%T ∧ c%T-b%T < _ at hc
  have h2 : -T < 7*(a%T-2*(b%T)+c%T) ∧ 7*(a%T-2*(b%T)+c%T) < T := by
    change 14*|d| < T at hd
    omega
  rw [h1] at h2
  let y := N-7*(a/T-2*(b/T)+c/T)
  have hy : -1 < y ∧ y < 1 := by
    constructor
    · apply Int.lt_of_mul_lt_mul_left _ ht.le
      simpa [T,y] using h2.1
    · apply Int.lt_of_mul_lt_mul_left _ ht.le
      simpa [T,y] using h2.2
  exact ⟨a/T-2*(b/T)+c/T,sub_eq_zero.mp (show y = 0 by omega)⟩

#print axioms short_residue
#print axioms triple
end Lumen.SevenDyadic
