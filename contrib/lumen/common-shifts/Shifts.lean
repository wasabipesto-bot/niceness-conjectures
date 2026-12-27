import LumenWindows
import Mathlib.Data.Nat.Prime.Basic

/- Contributor: Lumen, model GPT-6
   Issue 193. From the floor windows to a small simultaneous vector.
   T is the common denominator, g = b/T. -/
namespace Lumen.Shifts
open Lumen.Windows

theorem shift {T g x j z : ℕ} (hT : 0 < T) (hg : 0 < g)
    (hw : window (g*T) (g*T) x (g*z) =
      window (g*T) (g*T) (x+g*T*j) (g*z)) :
    ∃ E w : ℤ, (g:ℤ)*|E| ≤ T ∧
      E = 3*(j:ℤ)*z^2 + 6*T*j*x*z + (T:ℤ)^2*w := by
  have hh := pointExists (by positivity) (by positivity) hw
  push_cast at hh
  obtain ⟨P, hp⟩ := hh
  have hl := P.lo
  have hu := P.hi
  rw [hp] at hl hu
  let w : ℤ := 3*g*j^2*z + (3*(x:ℤ)^2*j + 3*x*g*T*j^2 + (g:ℤ)^2*T^2*j^3) - P.z
  let E : ℤ := 3*(j:ℤ)*z^2 + 6*T*j*x*z + (T:ℤ)^2*w
  refine ⟨E,w,?_,rfl⟩
  rw [← abs_of_nonneg (show 0 ≤ (g:ℤ) by positivity), ← abs_mul, abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (g:ℤ)^2*T by positivity)
    dsimp [E, w]
    linarith only [hl]
  · apply le_of_mul_le_mul_left _ (show 0 < (g:ℤ)^2*T by positivity)
    dsimp [E, w]
    linarith only [hu]

def det (i x y j u v k r s : ℤ) := i*(u*s-r*v) + j*(r*y-x*s) + k*(x*v-u*y)

def err (T i r z w : ℤ) := 3*i*z^2 + 6*T*i*r*z + T^2*w

theorem volume (T z t i j k r u v a b c d e f : ℤ) :
    T^3 ∣ det i (err T i r z a) (err T i r t b)
      j (err T j u z c) (err T j u t d) k (err T k v z e) (err T k v t f) := by
  refine ⟨6*z*det i (i*r) b j (j*u) d k (k*v) f +
    6*t*det i a (i*r) j c (j*u) k e (k*v) + T*det i a b j c d k e f, ?_⟩
  unfold err det
  ring

/-- In class d, a = j/d, U = E/d, q = T/d. -/
theorem minor (d q a b r s z u v : ℤ) :
    ∃ w : ℤ, a*err (d*q) b s z v - b*err (d*q) a r z u = d*q*w ∧
      q ∣ w - 6*a*b*(s-r)*z := by
  refine ⟨6*a*b*(s-r)*z + d*q*(a*v-b*u), ?_, d*(a*v-b*u), ?_⟩
  · unfold err
    ring
  · ring

/-- Remove a multiplier which need only be coprime to q.
    E = k*U, a = k*h. Retaining the coarse T-divisibility is essential. -/
theorem lift {T q k h : ℕ} (hT : 0 < T) (hd : q ∣ T) (hc : q.Coprime k)
    (z r U : ℤ) (coarse : (T:ℤ) ∣ U - 3*h*z^2)
    (fine : (T:ℤ)^2 ∣ (T/q:ℕ)*(k*U - 3*(k:ℤ)*h*z^2 - 6*T*k*h*r*z)) :
    (T:ℤ)*q ∣ U - 3*h*(z+T*r)^2 := by
  obtain ⟨w,hw⟩ := coarse
  have ht : (0:ℤ) < T := by omega
  have hd' : (T:ℤ) = (T/q:ℕ)*(q:ℤ) := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hd0 : (0:ℤ) < (T/q:ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hT hd) (Nat.pos_of_dvd_of_pos hd hT)
  have eq : (k*U - 3*(k:ℤ)*h*z^2 - 6*T*k*h*r*z) =
      (T:ℤ)*(k*(w-6*h*r*z)) := by
    linear_combination (k:ℤ)*hw
  rw [eq] at fine
  obtain ⟨v,hv⟩ := fine
  have hkv : (q:ℤ) ∣ k*(w-6*h*r*z) := by
    refine ⟨v, ?_⟩
    apply mul_left_cancel₀ (mul_pos hd0 ht).ne'
    calc
      _ = (T:ℤ)^2*v := by rw [mul_assoc]; exact hv
      _ = _ := by linear_combination (T:ℤ)*v*hd'
  have hw' : (q:ℤ) ∣ w-6*h*r*z := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul,
      Int.natAbs_natCast] at hkv
    exact hc.dvd_of_dvd_mul_left hkv
  obtain ⟨u,hu⟩ := hw'
  refine ⟨u-3*h*(T/q:ℕ)*r^2, ?_⟩
  linear_combination hw + (T:ℤ)*hu - 3*(h:ℤ)*T*r^2*hd'

/-- The multiplier 3 does not cost another factor at the enhanced modulus. -/
theorem content {Q T h : ℕ} (hd : Q ∣ T) (hc : Q.Coprime h) :
    (3*h).gcd (T*Q) = (3*h).gcd T := by
  by_cases h3 : 3 ∣ T
  · obtain ⟨a,rfl⟩ := h3
    rw [mul_assoc 3 a Q, Nat.gcd_mul_left, Nat.gcd_mul_left,
      Nat.gcd_comm h (a*Q), hc.gcd_mul_right_cancel, Nat.gcd_comm]
  · have hq : Q.Coprime 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
        (fun d => h3 (d.trans hd))
    rw [Nat.gcd_comm, (hq.mul_right hc).gcd_mul_right_cancel, Nat.gcd_comm]

#print axioms shift
#print axioms volume
#print axioms minor
#print axioms lift
#print axioms content
end Lumen.Shifts
