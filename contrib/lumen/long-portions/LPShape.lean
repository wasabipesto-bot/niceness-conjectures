import CRPRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.LongPortions
open Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D H : Finset ℕ} {w : Span}

def localSlope (q B : ℝ) (w : Span) := Lumen.CurvedUnits.slope q (w.lo/B)

structure Portion (q B : ℝ) (P Q : ℕ) (w : Span) : Prop where
  left : (P:ℝ) ≤ w.lo
  right : w.hi ≤ (P:ℝ)+1
  bottom : (Q:ℝ) ≤ height q B w.lo
  top : height q B w.hi ≤ (Q:ℝ)+1
  order : w.lo ≤ w.hi
  slopes : ∀ x ∈ Set.Icc w.lo w.hi, Lumen.CurvedUnits.slope q (x/B) ∈ Set.Icc (2/3:ℝ) 1
  wide : w.lo + depth (localSlope q B w) ≤ w.hi

def beginAt (b P : ℕ) (w : Span) := ⌈(b:ℝ)*(w.lo-P)⌉₊
def endAt (b P : ℕ) (w : Span) := ⌊(b:ℝ)*(w.hi-P)⌋₊

theorem from_inside (c : Cell q B (P:ℝ)) (h : Inside q B P w)
    (he : digit (rise q B w) = Q) : Portion q B P Q w := by
  refine ⟨h.left,h.right,?_,?_,by linarith only [h.fast.wide],?_,h.size.ge⟩
  · rw [← he]
    exact Nat.floor_le h.slow.nonneg
  · rw [← he]
    exact h.slow.top
  intro t ht
  have hx : t-P ∈ unit :=
    ⟨sub_nonneg.mpr (h.left.trans ht.1),by linarith only [ht.2,h.right]⟩
  have hs := c.bounds _ hx
  rw [speed,add_sub_cancel] at hs
  exact hs

variable (w0 : Portion q B P Q w)
include w0

theorem wide : w.lo + 61/100 ≤ w.hi := by
  have h := w0.order
  have hd : 61/100 ≤ depth (localSlope q B w) := (width (w0.slopes _ ⟨le_rfl,h⟩)).1
  linarith only [hd,w0.wide]

end Lumen.LongPortions
end
