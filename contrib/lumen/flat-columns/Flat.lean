import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- Contributor: Lumen, model GPT-6
   Shift, short combination and cost calculations in issue 187. -/
namespace Lumen.Flat

/-- The part of the cube increment that survives reduction modulo bB²,
after taking a step of jB in the prefix. Here B = bS. -/
theorem shift (b S j x y : ℤ) :
    let B := b*S
    ((x+j*B)*B+y)^3 - (x*B+y)^3 =
      B^2 * (3*j*y*(2*x*B+y)) + b*B^3 *
        (3*j*x^2*S + 3*j^2*S*(x*B+y) + j^3*b^2*S^3) := by
  dsimp
  ring

/-- If the signed remainder is small and nonzero, it determines
the step index. This uses B ≥ b². -/
theorem uniqueStep {B b z c j k : ℤ}
    (hb : 0 < b) (hB : b^2 ≤ B) (hz : z ≠ 0) (hs : |z| < b)
    (hj : 0 < j) (hj' : j < b) (hk : 0 < k) (hk' : k < b)
    (h1 : B ∣ c*j-z) (h2 : B ∣ c*k-z) : j = k := by
  have hd : B ∣ z*(j-k) := by
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h2
    exact ⟨k*u-j*v, by linear_combination k*hu - j*hv⟩
  have hu : |z*(j-k)| < B := by
    rw [abs_mul]
    have ha : |j-k| < b := abs_lt.mpr (by constructor <;> omega)
    have hm := mul_le_mul_of_nonneg_right hs.le (abs_nonneg (j-k))
    linarith only [hm, mul_lt_mul_of_pos_left ha hb, hB]
  obtain ⟨w, hw⟩ := hd
  by_contra h
  have hn := mul_ne_zero hz (sub_ne_zero.mpr h)
  rw [hw] at hn hu
  have hw' : w ≠ 0 := right_ne_zero_of_mul hn
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  rw [abs_mul, abs_of_pos hB'] at hu
  have ho : 1 ≤ |w| := by have := abs_pos.mpr hw'; omega
  linarith only [hu, mul_le_mul_of_nonneg_left ho hB'.le]

/-- The linear congruence in r loses at most twice gcd(z,b). -/
theorem divisor {B b z j y r k g : ℤ}
    (h : 3*j*y*(2*r*B+y) = z + k*b*B)
    (hg : g ∣ 6*j*y) (hb : g ∣ b) : g ∣ 2*z := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hb
  refine ⟨u*(2*r*B+y)-2*k*v*B, ?_⟩
  linear_combination -2*h + (2*r*B+y)*hu - 2*k*B*hv

/-- A small combination imposes exactness once the column count
exceeds the crude grid bound. This charges the cross term only once. -/
theorem grid {n K b M B U : ℝ} (hB : 0 < B)
    (hu : 0 < U) (hk : 0 < K) (h1 : B ≤ K*U) (h2 : M*U ≤ b*B)
    (hc : n*(B*M*U) ≤ (B+2*K*U)*(M*U+B)) :
    n*M ≤ M+(2*b+3)*K := by
  apply le_of_mul_le_mul_right _ (mul_pos hB hu)
  linarith only [hc, mul_le_mul_of_nonneg_left h1 hB.le,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ K*U by positivity)]

/-- The local exact triple is already too small to be a positive
multiple of the common reduced denominator. -/
theorem localTriple {a c h D Z M G Q : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < D)
    (hM : 0 < M) (hG : 0 < G) (hQ : 0 < Q)
    (hs : a+c ≤ 21/10*h) (hd : 2500000*D ≤ Z) (hg : G ≤ 3*M)
    (hz : h^2 * Z * M = Q) :
    a*c*(2*D)*G < Q := by
  have hh : 0 < h := by linarith only [ha, hc, hs]
  have hac : a*c ≤ 2*h^2 := by
    linarith only [sq_nonneg (a-c), pow_le_pow_left₀ (add_pos ha hc).le hs 2, sq_nonneg h]
  linarith only [mul_le_mul_of_nonneg_right hac (show 0 ≤ D*G by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ h^2*D by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ h^2*M by positivity), hz, hQ]

/-- Bounds for the two pieces of the second curvature cost.
Use u = b^(1/3), w = b^(1/24), v = b^(1/80). -/
theorem powers {b u w v T C : ℝ} (hb : 210 ≤ b) (hu : 0 < u)
    (hw : 0 < w) (ht : 0 < T) (hc : 0 < C)
    (wu : w^8 = u) (wb : w^24 = b) (vu : v^26 ≤ u)
    (ht1 : T ≤ 130*w) (ht2 : T ≤ 550*v)
    (alt : C = 1 ∨ 1250000*C ≤ T^2) :
    80*C^9*T^4 ≤ 130^4*b ∧ C^9*T^8 ≤ 130^8*u := by
  have hw1 : 1 ≤ w := by
    by_contra! h
    have := pow_lt_pow_left₀ h hw.le (by decide : (24:ℕ) ≠ 0)
    linarith only [this, wb, hb]
  have h20 : 80 ≤ w^20 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (6:ℕ) ≠ 0)
    have hi := pow_le_pow_left₀ (by norm_num) (hb.trans_eq wb.symm) 5
    linarith only [hh, hi]
  rcases alt with e | e
  · rw [e]
    constructor
    · linarith only [pow_le_pow_left₀ ht.le ht1 4,
        mul_le_mul_of_nonneg_right h20 (show 0 ≤ w^4 by positivity), wb]
    · linarith only [pow_le_pow_left₀ ht.le ht1 8, wu]
  have hC := pow_le_pow_left₀ (by positivity) e 9
  constructor
  · have h22 := pow_le_pow_right₀ hw1 (show 22 ≤ 24 by decide)
    linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ T^4 by positivity),
      pow_le_pow_left₀ ht.le ht1 22, h22, wb, hb]
  · linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ T^8 by positivity),
      pow_le_pow_left₀ ht.le ht2 26, vu, hu]

theorem secondCost {x y b u C T : ℝ} (hb : 210 ≤ b) (hu : 0 < u)
    (h4 : 80*C^9*T^4 ≤ 130^4*b) (h8 : C^9*T^8 ≤ 130^8*u)
    (hx : x^6*b^3 ≤ (23/5)^6*16*C^9*T^4)
    (hy : y^6*u*2500^2 ≤ (23/5)^6*4*C^9*T^8) :
    x+y ≤ 298 := by
  have bp : 0 < b := by linarith
  have h1 : x ≤ 16 := by
    by_contra! h
    have hi := pow_lt_pow_left₀ h (by norm_num) (by decide : (6:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb 2) bp.le,
      mul_lt_mul_of_pos_right hi (show 0 < b^3 by positivity), hx, h4, bp]
  have h2 : y ≤ 282 := by
    by_contra! h
    have hi := pow_lt_pow_left₀ h (by norm_num) (by decide : (6:ℕ) ≠ 0)
    linarith only [mul_lt_mul_of_pos_right hi hu, hy, h8, hu]
  linarith only [h1,h2]

/-- Primary curvature cost, two endpoint counts, nonflat and
remaining flat terms. The secondary curvature cost is x+y. -/
theorem assemble {a x y μ M C J f n : ℝ} (hM : 0 < M)
    (ha : a^3 ≤ (23/10)^3*(21/10)*2500000) (hxy : x+y ≤ 298)
    (hm : μ ≤ 17) (hm1 : μ ≤ 2*M) (hmc : C*μ ≤ 2*M)
    (hj : J*μ*M ≤ μ*M+C*μ) (hf : f ≤ 100)
    (count : n*μ*M ≤ (a+x+y+f+6*J*μ)*M + 18*(C+1)*μ) :
    n*μ ≤ 984 := by
  have h : a ≤ 400 := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by norm_num) (by decide : (3:ℕ) ≠ 0)
    linarith only [this, ha]
  apply le_of_mul_le_mul_right _ hM
  have hsum : a+x+y+f+6*μ ≤ 900 := by linarith only [h,hxy,hf,hm]
  linarith only [count, hj, hmc, hm1, mul_le_mul_of_nonneg_right hsum hM.le]

#print axioms shift
#print axioms uniqueStep
#print axioms divisor
#print axioms grid
#print axioms localTriple
#print axioms powers
#print axioms secondCost
#print axioms assemble
end Lumen.Flat
