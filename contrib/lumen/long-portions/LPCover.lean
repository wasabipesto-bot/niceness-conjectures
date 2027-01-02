import LPRound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.LongPortions
open Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D H : Finset ℕ} {w : Span}

theorem normalize (hb : 0 < b) (hB : 0 < B) (x : ℝ) :
    x/((b:ℝ)*B) = (x/b)/B := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  field_simp

theorem scale_at (hb : 0 < b) (hB : 0 < B) (q x : ℝ) :
    height q (b*B) (b*x) = (b:ℝ)*height q B x := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [height,height,normalize hb hB,mul_div_cancel_left₀ _ hp.ne',mul_assoc]

theorem cover (w0 : Portion q B P Q w) (p0 : Row q P B b)
    (hm : 10000 ≤ (b:ℝ)*B) (tr : Trim q B b P u v w) :
    Cover q B b P Q u v := by
  have hb : (0:ℝ) < b := by exact_mod_cast p0.base
  have hB := scale_pos p0
  have hpos : 0 < (b:ℝ)*B := by positivity
  refine ⟨p0,hm,tr.stop,?_,?_,?_⟩
  · intro i hi t ht
    obtain ⟨hl,hr⟩ := bounds tr hi
    rw [speed,normalize p0.base hB]
    apply w0.slopes
    rw [Set.mem_Icc,le_div_iff₀ hb,div_le_iff₀ hb]
    exact ⟨by linarith only [hl,ht.1],by linarith only [hr,ht.2]⟩
  · intro i hi
    have hl := mul_le_mul_of_nonneg_left w0.bottom hb.le
    rw [← scale_at p0.base hB] at hl
    exact hl.trans (height_mono p0.exponent hpos
      (mul_nonneg hb.le ((Nat.cast_nonneg _).trans w0.left)) (bounds tr hi).1)
  intro i hi
  have hh := mul_le_mul_of_nonneg_left w0.top hb.le
  rw [← scale_at p0.base hB,mul_add,mul_one] at hh
  apply le_trans _ hh
  apply height_mono p0.exponent hpos _ (bounds tr hi).2
  rw [index_cast]
  positivity

theorem reference (hq : power q) (w0 : Portion q B P Q w) (hB : 0 < B) :
    w.lo/B ∈ segment P B ∧ (w.lo/B)^q ∈ segment Q B ∧
    localSlope q B w ∈ Set.Icc (2/3:ℝ) 1 := by
  have hs := w0.slopes w.lo ⟨le_rfl,w0.order⟩
  refine ⟨⟨div_le_div_of_nonneg_right w0.left hB.le,
    div_le_div_of_nonneg_right (w0.order.trans w0.right) hB.le⟩,?_,hs⟩
  rw [Lumen.SlowChildren.segment,Set.mem_Icc,div_le_iff₀ hB,le_div_iff₀ hB,mul_comm _ B]
  have hh := height_mono hq hB ((Nat.cast_nonneg _).trans w0.left) w0.order
  exact ⟨w0.bottom,hh.trans w0.top⟩

end Lumen.LongPortions
end
