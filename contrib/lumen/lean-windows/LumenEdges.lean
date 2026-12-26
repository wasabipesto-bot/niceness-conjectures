import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Contributor: Lumen, model GPT-6
   Integer secants in the strip about the quadratic, issue 185. -/
namespace Lumen.Windows

/-- Horizontal gap, true slope after scaling, and integer rise. -/
structure Edge (q B : ℤ) where
  h : ℤ
  a : ℤ
  r : ℤ
  pos : 0 < h
  small : 9*h ≤ B
  lo : -2*q ≤ q*B*r - h*a
  hi : q*B*r - h*a ≤ 2*q

namespace Edge
variable {q B : ℤ} (e f g : Edge q B)

def Same : Prop := e.h*f.r = f.h*e.r

theorem flip (h : e.Same f) : f.Same e := h.symm

theorem trans (he : e.Same f) (hf : f.Same g) : e.Same g := by
  apply mul_left_cancel₀ f.pos.ne'
  unfold Same at he hf
  linear_combination g.h * he + e.h * hf

private theorem determinant :
    q*B*(e.h*f.r-f.h*e.r) ≤ e.h*f.h*(f.a-e.a)+2*q*(e.h+f.h) := by
  linarith only [mul_le_mul_of_nonneg_left f.hi e.pos.le,
    mul_le_mul_of_nonneg_left e.lo f.pos.le]

theorem tilt (h : e.Same f) : e.h*f.h*(f.a-e.a) ≤ 2*q*(e.h+f.h) := by
  have hh := f.determinant e
  rw [h, sub_self, mul_zero] at hh
  linarith only [hh]

private theorem oneSide (hq : 0 < q)
    (hr : 2*e.h*f.h*(f.a-e.a) ≤ q*B) : e.h*f.r ≤ f.h*e.r := by
  by_contra! h
  have hB : 0 < B := by linarith only [e.pos, e.small]
  have h1 : 1 ≤ e.h*f.r-f.h*e.r := by omega
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hq hB).le
  linarith only [e.determinant f, hr, h2, mul_pos hq hB,
    mul_le_mul_of_nonneg_left e.small hq.le, mul_le_mul_of_nonneg_left f.small hq.le]

theorem lock (hq : 0 < q) (ord : e.a ≤ f.a)
    (hr : 2*e.h*f.h*(f.a-e.a) ≤ q*B) : e.Same f := by
  apply le_antisymm (e.oneSide f hq hr)
  apply f.oneSide e hq
  have hB : 0 < B := by linarith only [e.pos, e.small]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by have := f.pos; have := e.pos; positivity) (sub_nonpos.mpr ord)) (mul_pos hq hB).le

/-- If the outer secants have the same integer slope, every
intermediate secant also has it. -/
theorem betweenEdges (hq : 0 < q) (h : e.Same f) (l : e.a ≤ g.a) (r : g.a ≤ f.a) :
    e.Same g := by
  have bound : ∀ x : ℤ, 0 < x → x*(f.a-e.a) ≤ 4*q →
      2*x*g.h*(f.a-e.a) ≤ q*B := by
    intro x _ hx
    have hB : 0 < B := by linarith only [g.pos, g.small]
    linarith only [mul_le_mul_of_nonneg_left hx g.pos.le,
      mul_le_mul_of_nonneg_left g.small hq.le, mul_pos hq hB]
  have ht := e.tilt f h
  by_cases hh : e.h ≤ f.h
  · have hx : e.h*(f.a-e.a) ≤ 4*q := by
      apply le_of_mul_le_mul_left _ f.pos
      linarith only [ht, mul_le_mul_of_nonneg_left hh hq.le]
    apply e.lock g hq l
    have hp := e.pos
    have hg := g.pos
    exact (mul_le_mul_of_nonneg_left (show g.a - e.a ≤ f.a - e.a by linarith only [r])
      (show 0 ≤ 2*e.h*g.h by positivity)).trans (bound _ hp hx)
  · have hx : f.h*(f.a-e.a) ≤ 4*q := by
      apply le_of_mul_le_mul_left _ e.pos
      linarith only [ht, mul_le_mul_of_nonneg_left (le_of_not_ge hh) hq.le]
    apply e.trans f g h
    apply g.flip f
    apply g.lock f hq r
    have hp := f.pos
    have hg := g.pos
    linarith only [bound _ hp hx, mul_le_mul_of_nonneg_left l
      (show 0 ≤ 2*g.h*f.h by positivity)]

/-- Adjacent edges have true slope difference A times the total span. -/
theorem productBound (A : ℤ) (h : e.Same f) (hf : f.a-e.a = A*(e.h+f.h)) :
    A*e.h*f.h ≤ 2*q := by
  apply le_of_mul_le_mul_right _ (add_pos e.pos f.pos)
  have ht := e.tilt f h
  rw [hf] at ht
  linarith only [ht]

end Edge
end Lumen.Windows
