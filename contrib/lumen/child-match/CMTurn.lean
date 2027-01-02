import FAPair
import FCClean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {P Q b i j r u v : ℕ} {D : Finset ℕ}

theorem turn (hp : q*p = 1) (hm : 0 < m) (hx : 0 ≤ x) :
    height p m (height q m x) = x := by
  rw [height,height,mul_div_cancel_left₀ _ hm.ne',← Real.rpow_mul (div_nonneg hx hm.le),
    hp,Real.rpow_one,mul_div_cancel₀ _ hm.ne']

theorem reciprocal (hp : q*p = 1) (hx : 0 < x) :
    1 / Lumen.CurvedUnits.slope p (x^q) = Lumen.CurvedUnits.slope q x := by
  have ht := Real.rpow_pos_of_pos hx q
  have pp : p ≠ 0 := by rintro rfl; simp at hp
  rw [Lumen.CurvedUnits.slope,Lumen.CurvedUnits.slope,Real.rpow_sub_one ht.ne',
    Real.rpow_sub_one hx.ne',← Real.rpow_mul hx.le,hp,Real.rpow_one]
  field_simp
  linear_combination -hp

theorem supports {w : Span} {k : ℝ} (hp : q*p = 1) (hm : 0 < m) (hw : Inside q m x w)
    (hx : 0 < w.lo) (hk : k = (digit (rise q m w):ℝ)) :
    Supports (graph p m k) (speed p m k) := by
  let s := (rise q m w).lo-k
  let t := (rise q m w).hi-k
  have h0 : 0 ≤ s := sub_nonneg.mpr (hk.le.trans (Nat.floor_le hw.slow.nonneg))
  have hst : s ≤ t := by unfold s t; linarith only [hw.slow.wide]
  have ht : t ≤ 1 := by unfold t; linarith only [hw.slow.top,hk]
  have hx' : 0 ≤ w.hi := by linarith only [hw.fast.wide,hx]
  have hs : k+s = height q m w.lo := add_sub_cancel _ _
  have he : k+t = height q m w.hi := add_sub_cancel _ _
  have h1 : graph p m k s = w.lo := by rw [graph,hs,turn hp hm hx.le]
  have h2 : graph p m k t = w.hi := by rw [graph,he,turn hp hm hx']
  have h3 : 1/speed p m k s = Lumen.CurvedUnits.slope q (w.lo/m) := by
    rw [speed,hs,height,mul_div_cancel_left₀ _ hm.ne',reciprocal hp (div_pos hx hm)]
  refine ⟨s,⟨h0,hst.trans ht⟩,t,⟨hst,ht⟩,?_,?_⟩
  · rw [h1,h2,← Int.natCast_floor_eq_floor hx.le,Int.cast_natCast]
    exact hw.fast.top
  rw [h1,h2,h3,hw.size,add_sub_cancel_left]

end Lumen.ChildMatch
end
