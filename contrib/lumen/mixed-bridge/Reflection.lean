-- Contributor: Lumen, model GPT-6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.MixedBridge

-- Integer scaling for the general phase in §1. Y = d W, C = 2m² times the constant.
def raw (m X Y η C k : ℤ) : ℤ :=
  (m+1)*(X*(m^2*k*(k-1)+2*η*m*k)+2*m^2*Y*k+C)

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
theorem collision {b M u u' v v' d f g i j k h : ℤ} (hm : 0 < M)
    (e₁ : u' - u = M*(b*i) + d) (e₂ : v' - v = M*(b*j) + f)
    (gap : h*(u - v) = M*k + g) (hh : h = 1 ∨ h = 2)
    (sign : (0 ≤ d ∧ d ≤ f) ∨ (d ≤ 0 ∧ f ≤ d))
    (lo : h*|f| ≤ |g|) (hi : 2*|g| ≤ M) :
    label b M u = label b M u' ∨ label b M v = label b M v' := by
  by_contra badLabels
  have a : ¬ (0 ≤ u % M + d ∧ u % M + d < M) :=
    fun t => badLabels (.inl (stable hm e₁ t.1 t.2))
  have c : ¬ (0 ≤ v % M + f ∧ v % M + f < M) :=
    fun t => badLabels (.inr (stable hm e₂ t.1 t.2))
  have u₁ := Int.emod_nonneg u hm.ne'
  have v₁ := Int.emod_nonneg v hm.ne'
  have u₂ := Int.emod_lt_of_pos u hm
  have v₂ := Int.emod_lt_of_pos v hm
  have eq : h*(u % M - v % M) - g = M * (k - h*(u/M) + h*(v/M)) := by
    linear_combination gap + h * Int.emod_add_mul_ediv u M - h * Int.emod_add_mul_ediv v M
  have bad : (0 < h*(u % M - v % M) - g ∧ h*(u % M - v % M) - g < M) ∨
      (-M < h*(u % M - v % M) - g ∧ h*(u % M - v % M) - g < 0) := by
    have hf := le_abs_self f
    have hfn := neg_le_abs f
    have hgn := abs_nonneg g
    have hg : |g| = g ∨ |g| = -g := abs_choice g
    rcases hh with rfl | rfl <;> omega
  rw [eq] at bad
  let r := k - h*(u/M) + h*(v/M)
  change (0 < M*r ∧ M*r < M) ∨ (-M < M*r ∧ M*r < 0) at bad
  rcases le_or_gt r (-1) with hn | hn
  · have := mul_le_mul_of_nonneg_left hn hm.le
    omega
  rcases le_or_gt r 0 with hz | hp
  · rw [show r = 0 by omega, mul_zero] at bad
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ r by omega) hm.le
  omega

theorem pair (m X Y η C c q D ζ τ L i : ℤ)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*(η*ζ+q*Y)) = m*L) :
    raw m X Y η C (c+i*q*D) - raw m X Y η C (c-i*q*D) =
      (2*m^3)*((m+1)*(ζ*i*D*(2*c-1)+i*L)) + 4*(m+1)*m*η*i*D*τ := by
  unfold raw
  linear_combination 2*(m+1)*i*D*(m^2*(2*c-1)+2*η*m)*hX + 2*(m+1)*m^2*i*hw

/-- §2 with X = dZ, ζ = dH and τ = dt. The two inequalities use units of
    1/(2m³) and twice the distance to the nearest half-integer. -/
theorem short_test (m X Y η C c q D ζ τ L : ℤ) (hm : 0 < m)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*(η*ζ+q*Y)) = m*L)
    (lo : 2*|4*(m+1)*m*η*2*D*τ| ≤ |(-2)*D*τ*m*(3*q*D*m-2*η*(m+1))|)
    (hi : 2*|(-2)*D*τ*m*(3*q*D*m-2*η*(m+1))| ≤ 2*m^3) :
    let l := fun j => label (m+1) (2*m^3) (raw m X Y η C j)
    l (c-1*q*D) = l (c+1*q*D) ∨ l (c-2*q*D) = l (c+2*q*D) := by
  apply collision (k := (m+1)*(ζ*D*(2*c-3*q*D-1)+L)-3*τ*q*D^2)
    (by positivity) (pair m X Y η C c q D ζ τ L 1 hX hw)
    (pair m X Y η C c q D ζ τ L 2 hX hw) _ (.inr rfl) _ lo hi
  · unfold raw
    linear_combination 2*(m+1)*D*(m^2*(2*c-3*q*D-1)+2*η*m)*hX + 2*(m+1)*m^2*hw
  · have hs : 4*(m+1)*m*η*2*D*τ = 2*(4*(m+1)*m*η*1*D*τ) := by ring
    omega

/-- If two translated pairs both miss, the centred residue of 2ηZ has
    the strict bound (3), expressed here in the same units as the labels. -/
theorem translated (m Z W η C c q D H t L J R s : ℤ) (hm : 0 < m)
    (hJ : 27*J = 2*m) (hX : q*Z = m*H + t)
    (hw : 27*D*(t*(2*c-1)+2*(η*H+q*W)) = m*L)
    (hr : 2*η*Z = m*R+s) (hc : 2*|2*m^2*s| ≤ 2*m^3) :
    let l := fun j => label (m+1) (2*m^3) (raw m (27*Z) (27*W) η C j)
    l (c-1*q*D) ≠ l (c+1*q*D) → l (c+J-1*q*D) ≠ l (c+J+1*q*D) →
    |2*m^2*s| < |4*(m+1)*m*η*1*D*(27*t)| := by
  intro l h₁ h₂
  have hx : q*(27*Z) = m*(27*H) + 27*t := by linear_combination 27*hX
  have ha : D*(27*t*(2*c-1)+2*(η*(27*H)+q*(27*W))) = m*L := by
    linear_combination hw
  have hb : D*(27*t*(2*(c+J)-1)+2*(η*(27*H)+q*(27*W))) = m*(L+4*D*t) := by
    linear_combination hw + 2*D*t*hJ
  by_contra! hf
  refine (collision (k := (m+1)*(Z*(2*(c-1*q*D)+J-1)+2*W+R)+s) (by positivity)
    (pair m _ _ η C (c+J) q D _ _ _ 1 hx hb)
    (pair m _ _ η C c q D _ _ _ 1 hx ha) ?_ (.inl rfl) ?_ ?_ hc).elim h₂ h₁
  · unfold raw
    linear_combination (m+1)*(m^2*Z*(2*(c-1*q*D)+J-1)+2*m*η*Z+2*m^2*W)*hJ +
      2*m^2*(m+1)*hr
  · omega
  · simpa only [one_mul] using hf

/-- The 7.1 criterion, including the size inequalities for either sign. -/
theorem reflection (m X Y η C c q D ζ τ L : ℤ) (hm : 10 ≤ m)
    (hη : η = 1 ∨ η = -1) (hd : 0 < D) (hq : 4 ≤ q*D)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*(η*ζ+q*Y)) = m*L)
    (ht : 71*|τ| *q*D^2 ≤ 10*m) :
    let l := fun j => label (m+1) (2*m^3) (raw m X Y η C j)
    l (c-1*q*D) = l (c+1*q*D) ∨ l (c-2*q*D) = l (c+2*q*D) := by
  have mp : 0 < m := by omega
  have hm' : 0 ≤ m+1 := by omega
  have hqm := mul_le_mul_of_nonneg_right hq mp.le
  have h₁ : 8*(m+1) ≤ 3*q*D*m-2*η*(m+1) := by
    rcases hη with h | h <;> rw [h] <;> linarith only [hm,hqm]
  have h₂ : 20*(3*q*D*m-2*η*(m+1)) ≤ 71*q*D*m := by
    rcases hη with h | h <;> rw [h] <;> linarith only [hm,hqm]
  have h₃ : 0 ≤ 3*q*D*m-2*η*(m+1) := by linarith only [h₁,hm]
  have h₄ : |η| = 1 := by rcases hη with h | h <;> rw [h] <;> decide
  have nn : 0 ≤ D*|τ| *m := by positivity
  apply short_test m X Y η C c q D ζ τ L mp hX hw
  · simp only [abs_mul, abs_of_nonneg h₃, abs_of_nonneg mp.le, abs_of_nonneg hm',
      abs_of_nonneg hd.le, h₄, show |(-2:ℤ)| = 2 by decide, show |(4:ℤ)| = 4 by decide,
      show |(2:ℤ)| = 2 by decide]
    linarith only [mul_le_mul_of_nonneg_left h₁ nn]
  · simp only [abs_mul, abs_of_nonneg h₃, abs_of_nonneg mp.le, abs_of_nonneg hd.le,
      show |(-2:ℤ)| = 2 by decide]
    linarith only [mul_le_mul_of_nonneg_left h₂ nn, mul_le_mul_of_nonneg_right ht (sq_nonneg m)]

#print axioms reflection
#print axioms translated
end Lumen.MixedBridge
