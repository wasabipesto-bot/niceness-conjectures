import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.Dyadic

-- Rounding argument adapted from ../cofactor-four/Four.lean.
-- Allow the two left endpoints to differ by half-integer multiples of M.
def raw (m X k : ℤ) : ℤ :=
  (m+1)*X*(m^2*k*(k-1)+2*m*k+2)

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
    (gap : 2*(u - v) = M*k - 2*g)
    (size : (0 ≤ d ∧ d ≤ f ∧ f < g ∧ 4*g ≤ M) ∨
            (d ≤ 0 ∧ f ≤ d ∧ g < f ∧ -4*g ≤ M)) :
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
  have eq : 2*((u % M - v % M) + g) = M * (k - 2*(u/M) + 2*(v/M)) := by
    linear_combination gap + 2 * Int.emod_add_mul_ediv u M - 2 * Int.emod_add_mul_ediv v M
  have bad : (0 < 2*((u % M - v % M) + g) ∧ 2*((u % M - v % M) + g) < M) ∨
      (-M < 2*((u % M - v % M) + g) ∧ 2*((u % M - v % M) + g) < 0) := by omega
  rw [eq] at bad
  rcases le_or_gt (k - 2*(u/M) + 2*(v/M)) (-1) with hn | hn
  · have := mul_le_mul_of_nonneg_left hn hm.le
    omega
  rcases le_or_gt (k - 2*(u/M) + 2*(v/M)) 0 with hz | hp
  · rw [show k - 2*(u/M) + 2*(v/M) = 0 by omega, mul_zero] at bad
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k - 2*(u/M) + 2*(v/M) by omega) hm.le
  omega

theorem pair (m X c q D ζ τ L i : ℤ)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*ζ) = m*L) :
    raw m X (c+i*q*D) - raw m X (c-i*q*D) =
      (2*m^3)*((m+1)*(ζ*i*D*(2*c-1)+i*L)) + 4*(m+1)*m*i*D*τ := by
  unfold raw
  linear_combination 2*(m+1)*i*D*(m^2*(2*c-1)+2*m)*hX + 2*(m+1)*m^2*i*hw

/-- §2.1, the reflection including wrap and both signs. size gives
the displacement and separation comparisons in units of 1/(2m³). -/
theorem reflection (m X c q D ζ τ L : ℤ) (hm : 0 < m)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*ζ) = m*L)
    (size :
      let d := 4*(m+1)*m*1*D*τ
      let f := 4*(m+1)*m*2*D*τ
      let g := D*τ*m*(3*q*D*m-2*(m+1))
      (0 ≤ d ∧ d ≤ f ∧ f < g ∧ 4*g ≤ 2*m^3) ∨
      (d ≤ 0 ∧ f ≤ d ∧ g < f ∧ -4*g ≤ 2*m^3)) :
    let l := fun j => label (m+1) (2*m^3) (raw m X j)
    l (c-1*q*D) = l (c+1*q*D) ∨ l (c-2*q*D) = l (c+2*q*D) := by
  apply collision (k := (m+1)*(ζ*D*(2*c-3*q*D-1)+L)-3*τ*q*D^2)
    (g := D*τ*m*(3*q*D*m-2*(m+1))) (by positivity)
    (pair m X c q D ζ τ L 1 hX hw) (pair m X c q D ζ τ L 2 hX hw) _ size
  unfold raw
  linear_combination 2*(m+1)*D*(m^2*(2*c-3*q*D-1)+2*m)*hX + 2*(m+1)*m^2*hw

/-- §5.2, at a reduced even denominator r, shifting by r negates
the exponential of a Q(n)/(2r). Here a, A, B are odd. -/
theorem shift (a A B C r n u v w z : ℤ)
    (ha : a = 2*u+1) (hA : A = 2*v+1) (hB : B = 2*w+1) (hr : r = 2*z) :
    ∃ j : ℤ, a*((A*(n+r)^2+B*(n+r)+C)-(A*n^2+B*n+C)) = r*(2*j+1) := by
  refine ⟨a*A*(n+z)+a*w+u, ?_⟩
  subst a A B r
  ring

#print axioms reflection
#print axioms shift
end Lumen.Dyadic
