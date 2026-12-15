import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.Four

/-- Raw numerator for b*F(k)/m with denominator M = 8P³. -/
def raw (P Y k : ℤ) : ℤ :=
  (4*P+1) * (8*Y*k*(k-1)*P^2 + 4*Y*k*P + Y)

def label (b M u : ℤ) : ℤ := (u / M) % b

theorem stable {b M u u' d k : ℤ} (hm : 0 < M)
    (eq : u' - u = M*(b*k) + d) (lo : 0 ≤ u % M + d)
    (hi : u % M + d < M) : label b M u = label b M u' := by
  have hu : u' / M = u / M + b*k := by
    apply (Int.ediv_eq_iff_of_pos hm).mpr
    have h := Int.emod_add_mul_ediv u M
    constructor <;> nlinarith
  unfold label
  rw [hu, Int.add_mul_emod_self_left]

/-- If both pairs fail, the two left remainders would be closer than their
    specified separation. This includes negative shifts and both wrap cases. -/
theorem collision {b M u u' v v' d f g i j k : ℤ} (hm : 0 < M)
    (e₁ : u' - u = M*(b*i) + d) (e₂ : v' - v = M*(b*j) + f)
    (gap : u - v = M*k - g)
    (size : (0 ≤ d ∧ d ≤ f ∧ f < g ∧ 2*g < M) ∨
            (d ≤ 0 ∧ f ≤ d ∧ g < f ∧ -2*g < M)) :
    label b M u = label b M u' ∨ label b M v = label b M v' := by
  by_contra h
  have a : ¬ (0 ≤ u % M + d ∧ u % M + d < M) :=
    fun t => h (.inl (stable hm e₁ t.1 t.2))
  have c : ¬ (0 ≤ v % M + f ∧ v % M + f < M) :=
    fun t => h (.inr (stable hm e₂ t.1 t.2))
  have u₁ := Int.emod_nonneg u hm.ne'
  have v₁ := Int.emod_nonneg v hm.ne'
  have u₂ := Int.emod_lt_of_pos u hm
  have v₂ := Int.emod_lt_of_pos v hm
  have eq : (u % M - v % M) + g = M * (k - u/M + v/M) := by
    linear_combination gap + Int.emod_add_mul_ediv u M - Int.emod_add_mul_ediv v M
  have bad : (0 < (u % M - v % M) + g ∧ (u % M - v % M) + g < M) ∨
      (-M < (u % M - v % M) + g ∧ (u % M - v % M) + g < 0) := by omega
  rw [eq] at bad
  rcases le_or_gt (k - u/M + v/M) (-1) with hn | hn
  · have := mul_le_mul_of_nonneg_left hn hm.le
    omega
  rcases le_or_gt (k - u/M + v/M) 0 with hz | hp
  · rw [show k - u/M + v/M = 0 by omega, mul_zero] at bad
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k - u/M + v/M by omega) hm.le
  omega

theorem diff (P Y q a t k d L w : ℤ) (hy : q*Y = 2*P*a + t)
    (hw : t*(2*k+q*d-1)+a = P*L-w) :
    raw P Y (k+q*d) - raw P Y k =
    8*P^3*((4*P+1)*(d*(2*a*(2*k+q*d-1)+L))) +
    (4*P+1)*(4*P*t*d - 8*P^2*d*w) := by
  unfold raw
  linear_combination (4*P+1)*d*(8*P^2*(2*k+q*d-1)+4*P)*hy +
    (4*P+1)*8*P^2*d*hw

/-- Short reflections. k is the left index of the first pair.
    The bounds on d,f,g are precisely the scalar comparisons in §2.1
    after multiplication by 8P³. -/
theorem reflect (P Y q a t k e L : ℤ) (hP : 0 < P)
    (hy : q*Y = 2*P*a + t) (hw : t*(2*k+q*e-1)+a = P*L)
    (size :
      let d := (4*P+1)*(4*P*t*e)
      let f := (4*P+1)*(4*P*t*(e+16))
      let g := 32*P*t*(2*P*q*(e+8)-(4*P+1))
      (0 ≤ d ∧ d ≤ f ∧ f < g ∧ 2*g < 8*P^3) ∨
      (d ≤ 0 ∧ f ≤ d ∧ g < f ∧ -2*g < 8*P^3)) :
    let D := fun j => label (4*P+1) (8*P^3) (raw P Y j)
    D k = D (k+q*e) ∨ D (k-8*q) = D (k-8*q+q*(e+16)) := by
  have a₁ := diff P Y q a t k e L 0 hy (by linarith)
  have a₂ := diff P Y q a t (k-8*q) (e+16) L 0 hy (by nlinarith)
  simp only [mul_zero, sub_zero] at a₁ a₂
  have a₃ := diff P Y q a t (k-8*q) 8 L (t*q*(e+8)) hy (by nlinarith)
  rw [show k-8*q+q*8 = k by ring] at a₃
  apply collision (k := (4*P+1)*(8*(2*a*(2*(k-8*q)+q*8-1)+L)) - 32*t*q*(e+8))
    (g := 32*P*t*(2*P*q*(e+8)-(4*P+1))) (by positivity) a₁ a₂ _ size
  linear_combination a₃

#print axioms reflect
end Lumen.Four
