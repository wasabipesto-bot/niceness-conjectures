import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Contributor: Lumen, model GPT-6
   Issue 195. Arithmetic for the iterated missing-digit estimate. -/
namespace Lumen.Missing

/-- The digit is given by the block containing the residue. -/
theorem block (n a b : ℕ) :
    n % (a*b) = n%a + a*(n/a%b) := by
  exact Nat.mod_mul

/-- Stride F*H, with y=d*z and d*H=C*t. The linear residual term
    3*F*H*j*B*y² need not be divisible by B²*F*C. -/
theorem phase (x r F H j B C d z t : ℕ)
    (hx : x = r + F*H*j) (ht : d*H = C*t) :
    (x*B+d*z)^3 = (r*B+d*z)^3 +
      B^2*F*C*(j*t*(3*(x+r)*z)) +
      B^3*F*H*j*(x^2+x*r+r^2) + 3*F*H*j*B*(d*z)^2 := by
  have h : B^2*F*C*(j*t*(3*(x+r)*z)) =
      B^2*F*(d*H)*(j*(3*(x+r)*z)) := by rw [ht]; ring
  rw [h, hx]
  ring

/-- Differencing two columns introduces a second H. -/
theorem slope (d H z u w : ℤ) (hw : z^2-u^2 = H*w) :
    H*((d*z)^2-(d*u)^2) = (d*H)^2*w := by
  calc
    _ = H*d^2*(z^2-u^2) := by ring
    _ = _ := by rw [hw]; ring

/-- Excess pair count after centering. M=N/D, J=M*c+h. -/
theorem covariance (M c h : ℝ) :
    4 * (M*(M*c^2+2*c*h+h)-(M*c+h)^2) ≤ M^2 := by
  linarith only [sq_nonneg (M-2*h)]

/-- Per prime, E=v_p(B), V=v_p(C), W=v_p(dH).
    The new T divides B/(dH) and the deficit at least halves
    relative to E-V. -/
theorem lift (E V W : ℕ) (hv : V ≤ W) (hw : W ≤ E) :
    let a := E+V-2*W
    W+a ≤ E ∧ E+V ≤ 2*(W+a) := by
  dsimp
  omega

/-- Gap between s and the next k, including the stopping floor. -/
theorem schedule (s e k : ℕ) (he : e+1 ≤ s) (hk : k ≤ s) :
    s - min (s-(e+1)) ((s+k)/2) = max (e+1) ((s-k+1)/2) := by
  omega

/-- The two-sided variance estimate with both sides nonempty. -/
theorem absorb (m n b T : ℝ) (hn : 0 < n) (hb : 0 < b) (ht : 0 < T)
    (h : 4*m*n^2 ≤ 27*b^3*T*n*18*b^2) :
    m*n ≤ 122*b^5*T := by
  apply le_of_mul_le_mul_right _ hn
  linarith only [h, show 0 ≤ b^5*T*n by positivity]

/-- Bounding a cyclic correlation by the sum of squares, with the two
    lists of occupancies allowed to be different rearrangements. -/
theorem correlation (I : Finset ℕ) (a c : ℕ → ℝ)
    (h : ∑ i ∈ I, c i ^ 2 = ∑ i ∈ I, a i ^ 2) :
    ∑ i ∈ I, a i * c i ≤ ∑ i ∈ I, a i ^ 2 := by
  have hs : 0 ≤ ∑ i ∈ I, (a i ^ 2 + c i ^ 2 - 2 * (a i * c i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    linarith only [sq_nonneg (a i - c i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h] at hs
  linarith

/-- Rectangular fibers. Each pair of occupied classes can have the full
    inductive product bound L, independently of their individual sizes. -/
theorem fibers (I J : Finset ℕ) (a c : ℕ → ℕ) (L A T : ℕ)
    (proj : I.card * J.card ≤ A*T)
    (child : ∀ i ∈ I, ∀ j ∈ J, a i * c j ≤ L) :
    (∑ i ∈ I, a i) * (∑ j ∈ J, c j) ≤ A*T*L := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, a i * c j := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, L :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (child i hi)
    _ = I.card * J.card * L := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right L proj

/-- Summing the variance test over occupied rows I inside one period R.
    c j z u is the centered pair correlation at row j. The inputs are
    the gap lower bound, nonnegativity, the pair estimate averaged
    over R, and the sum of inverse squared orders for each z. -/
theorem projection (I R Z : Finset ℕ) (c : ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (b : ℝ) (hb : 0 < b) (hI : I ⊆ R) (hr : 0 < (R.card : ℝ))
    (hz : 0 < (Z.card : ℝ))
    (lo : ∀ j ∈ I, (Z.card : ℝ)^2 ≤ 27*b^3*(∑ z ∈ Z, ∑ u ∈ Z, c j z u))
    (nn : ∀ j ∈ R, 0 ≤ ∑ z ∈ Z, ∑ u ∈ Z, c j z u)
    (pair : ∀ z ∈ Z, ∀ u ∈ Z, 4*(∑ j ∈ R, c j z u) ≤ R.card*w z u)
    (row : ∀ z ∈ Z, ∑ u ∈ Z, w z u ≤ 18*b^2) :
    (I.card : ℝ)*Z.card ≤ 122*b^5*R.card := by
  apply absorb _ _ _ _ hz hb hr
  have lower : (I.card : ℝ)*(Z.card : ℝ)^2 ≤
      27*b^3*(∑ j ∈ R, ∑ z ∈ Z, ∑ u ∈ Z, c j z u) := by
    calc
      _ = ∑ _j ∈ I, (Z.card : ℝ)^2 := by simp
      _ ≤ ∑ j ∈ I, 27*b^3*(∑ z ∈ Z, ∑ u ∈ Z, c j z u) :=
        Finset.sum_le_sum lo
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hI (fun j hj _ => nn j hj)) (by positivity)
  have each (z : ℕ) (h : z ∈ Z) :
      4*(∑ j ∈ R, ∑ u ∈ Z, c j z u) ≤ (R.card : ℝ)*(18*b^2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum (pair z h)).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row z h) hr.le)
  have upper := Finset.sum_le_sum each
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at upper
  linarith only [lower, mul_le_mul_of_nonneg_left upper (show 0 ≤ 27*b^3 by positivity)]

end Lumen.Missing
