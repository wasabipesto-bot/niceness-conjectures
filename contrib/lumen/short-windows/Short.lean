import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6
   The slope inequality and final numerical implications for issue 167. -/
namespace Lumen.Short

/-- At slope index i we control the partial sum of the
reciprocal slope denominators before i, c is the selected derivative.
Each step pays for the denominator on the left. -/
theorem slopes {N : ℕ} {R ε a L : ℝ} (hR : 0 < R) (he : 0 ≤ ε)
    (hD : a*R^2 = 2*ε) (hsmall : 24*ε*R ≤ 1)
    (q c : ℕ → ℝ) (hq : ∀ i ≤ N, 1 ≤ q i ∧ q i ≤ R)
    (hgap : ∀ i < N, 1 ≤ (c (i+1)-c i)*q i*q (i+1) + 2*ε*(q i+q (i+1)))
    (hspan : c N - c 0 ≤ 2*a*L) :
    R * (∑ i ∈ Finset.range (N+1), 1/q i) ≤ R + 24/5*L*ε := by
  have step (i : ℕ) (hi : i < N) : 5/6 * (1/q i) ≤ (c (i+1)-c i)*R := by
    have hiq := hq i hi.le
    have hjq := hq (i+1) hi
    have hqi : 0 < q i := by linarith
    have hqj : 0 < q (i+1) := by linarith
    have hg : 5/6 ≤ (c (i+1)-c i)*q i*q (i+1) := by
      linarith only [hgap i hi, hsmall,
        mul_le_mul_of_nonneg_left (add_le_add hiq.2 hjq.2) he]
    have hp : 0 ≤ (c (i+1)-c i)*q i := by
      by_contra! hn
      linarith only [hg, mul_neg_of_neg_of_pos hn hqj]
    apply (mul_le_mul_iff_left₀ hqi).mp
    rw [mul_assoc, one_div, inv_mul_cancel₀ hqi.ne']
    linarith only [hg, mul_le_mul_of_nonneg_left hjq.2 hp]
  have tot (k : ℕ) (hk : k ≤ N) :
      5/6 * (∑ i ∈ Finset.range k, 1/q i) ≤ (c k-c 0)*R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [step k hk, ih (by omega)]
  have hlast : 1/q N ≤ 1 := (div_le_self (by norm_num) (hq N le_rfl).1)
  have hub := (tot N le_rfl).trans (mul_le_mul_of_nonneg_right hspan hR.le)
  rw [Finset.sum_range_succ]
  linarith only [mul_le_mul_of_nonneg_right hub hR.le,
    mul_le_mul_of_nonneg_left hlast hR.le, congrArg (fun x => L*x) hD]

#print axioms slopes

/-- Combine the inverse and pair bounds. Here w = 1/M, u³ = dBw/b,
v² = bB w²/d. We use 400 v² ≤ bB w. -/
theorem assemble {b t B m n w u v d : ℝ}
    (hb : 0 < b) (ht : 0 < t) (hb' : b ≤ 209) (htb : t^3 = b) (hB : b ≤ B)
    (hm : 0 ≤ m) (hm' : m ≤ b*B) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hd : d*m ≤ 600*b*B) (hu : b*u^3 = d*B*w) (hv : 400*v^2 ≤ b*B*w)
    (hinv : m^2*w ≤ 5625*b*B) (hpc : n ≤ 23/10*u+2*v+2+20*w) :
    m*n ≤ 1000*t*B := by
  have hBp := hb.trans_le hB
  have h1 : m*u ≤ 150*t*B := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [congrArg (fun x => x*m^3) hu,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ m^2*w*B by positivity),
      mul_le_mul_of_nonneg_left hinv (show 0 ≤ b*B^2 by positivity),
      congrArg (fun x => x*b*B^3) htb]
  have h2 : m*v ≤ 15/4*b*B := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg m),
      mul_le_mul_of_nonneg_left hinv (show 0 ≤ b*B by positivity)]
  have h3 : m*w ≤ 75*B := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ m^2*w by positivity),
      hinv, mul_le_mul_of_nonneg_right hB hBp.le]
  have h4 : m*w ≤ 18*t*B := by
    rcases le_total (25/6) t with h|h
    · linarith only [h3, mul_le_mul_of_nonneg_right h hBp.le]
    · have ht2 := pow_le_pow_left₀ ht.le h 2
      have h5 : b ≤ 18*t := by
        linarith only [htb, mul_le_mul_of_nonneg_right ht2 ht.le, ht]
      linarith only [mul_le_mul_of_nonneg_left hw' hm, hm',
        mul_le_mul_of_nonneg_right h5 hBp.le]
  have hmn := mul_le_mul_of_nonneg_left hpc hm
  have hp := mul_pos ht hBp
  rcases le_total t 5 with h|h
  · have h5 : b ≤ 25*t := by
      linarith only [htb, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 2) ht.le]
    linarith only [h1,h2,h4,hm',hmn,mul_le_mul_of_nonneg_right h5 hBp.le,hp]
  · have h6 : t ≤ 6 := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
      (by linarith only [htb,hb'])
    have h5 : b ≤ 36*t := by
      linarith only [htb, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h6 2) ht.le]
    linarith only [h1,h2,h3,hm',hmn,mul_le_mul_of_nonneg_right h5 hBp.le,hp,
      mul_le_mul_of_nonneg_right h hBp.le]

#print axioms assemble

/-- Two disjoint ordered triples with the same slope. After subtracting
the slope, g is quadratic, and c and e are the intercepts. -/
theorem parallel {x y z w a β γ c e ε q : ℝ}
    (ha : 0 ≤ a) (he : 0 < ε) (hq : 0 < q)
    (h1 : 2*q ≤ y-x) (h2 : 2*q ≤ w-z) (hyz : y < z)
    (hN : ε*(w-x) ≤ 1)
    (g : ℝ → ℝ) (hg : ∀ u, g u = a*u^2 + β*u + γ)
    (hx : |g x - c| < ε) (hy : |g y - c| < ε)
    (hz : |g z - e| < ε) (hw : |g w - e| < ε) :
    q * |e-c| < 1 := by
  have sec (u v : ℝ) : g v - g u = (a*(u+v)+β)*(v-u) := by
    rw [hg v, hg u]
    ring
  rw [abs_lt] at hx hy hz hw
  have low : -ε < q*(a*(x+y)+β) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < y-x by linarith)).mp
    linarith only [mul_le_mul_of_nonneg_left h1 he.le,
      mul_lt_mul_of_pos_left (show -2*ε < g y - g x by linarith) hq,
      congrArg (fun u => q*u) (sec x y)]
  have high : q*(a*(z+w)+β) < ε := by
    apply (mul_lt_mul_iff_left₀ (show 0 < w-z by linarith)).mp
    linarith only [mul_le_mul_of_nonneg_left h2 he.le,
      mul_lt_mul_of_pos_left (show g w - g z < 2*ε by linarith) hq,
      congrArg (fun u => q*u) (sec z w)]
  have l : -ε < q*(a*(y+z)+β) := by
    linarith only [low, mul_nonneg (mul_nonneg hq.le ha) (show 0 ≤ z-x by linarith)]
  have u : q*(a*(y+z)+β) < ε := by
    linarith only [high, mul_nonneg (mul_nonneg hq.le ha) (show 0 ≤ w-y by linarith)]
  have bound : ε*(z-y) + 2*q*ε ≤ 1 := by
    linarith only [hN, mul_le_mul_of_nonneg_left h1 he.le, mul_le_mul_of_nonneg_left h2 he.le,
      mul_pos he hq]
  rw [← abs_of_pos hq, ← abs_mul, abs_lt]
  constructor
  · linarith only [bound, mul_lt_mul_of_pos_right l (sub_pos.mpr hyz),
      congrArg (fun t => q*t) (sec y z),
      mul_lt_mul_of_pos_left (show g z - g y - 2*ε < e - c by linarith) hq]
  · linarith only [bound, mul_lt_mul_of_pos_right u (sub_pos.mpr hyz),
      congrArg (fun t => q*t) (sec y z),
      mul_lt_mul_of_pos_left (show e - c < g z - g y + 2*ε by linarith) hq]

#print axioms parallel
end Lumen.Short
