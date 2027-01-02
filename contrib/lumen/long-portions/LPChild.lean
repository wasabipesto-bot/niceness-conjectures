import LPCover

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.LongPortions
open Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D H : Finset ℕ} {w : Span}

def children (q B : ℝ) (b P Q : ℕ) (w : Span) (D H : Finset ℕ) :=
  fresh q B b P Q D H (beginAt b P w) (endAt b P w)

structure Descendant (q B : ℝ) (b P Q : ℕ) (w : Span) (D H : Finset ℕ) (i : ℕ) : Prop where
  left : b*w.lo ≤ (fast q B b P i).lo
  right : (fast q B b P i).hi ≤ b*w.hi
  portion : Portion q (b*B) (b*P+i) (b*Q + label q B b P Q i) (fast q B b P i)
  first : i < b
  second : label q B b P Q i < b
  distinct : i ≠ label q B b P Q i
  fst_new : i ∉ D ∪ H
  snd_new : label q B b P Q i ∉ D ∪ H

theorem descendant (w0 : Portion q B P Q w) (p0 : Row q P B b)
    (hm : 10000 ≤ (b:ℝ)*B) (hb : 4 ≤ b) (hi : i ∈ children q B b P Q w D H) :
    Descendant q B b P Q w D H i := by
  have tr := trim w0 hb
  have c := cover w0 p0 hm tr
  obtain ⟨h,he,h1,h2⟩ := mem_filter.mp hi
  obtain ⟨hk,hd⟩ := mem_filter.mp h
  obtain ⟨hr,hi',_⟩ := mem_filter.mp hk
  have s := chosen c hk
  have hq := label_spec c hk
  have hcell := cell c hr
  obtain ⟨hl,hu⟩ := bounds tr hr
  refine ⟨hl.trans s.left,s.right.trans hu,?_,lt_of_lt_of_le (mem_Ico.mp hr).2 tr.stop,
    hq.2,Ne.symm he,fun hn => (mem_union.mp hn).elim hi' h1,
    fun hn => (mem_union.mp hn).elim hd h2⟩
  apply from_inside
  · rw [← index_cast]; exact hcell
  · rw [← index_cast]; exact s
  · exact hq.1

theorem nested (h : Descendant q B b P Q w D H i) (hb : 0 < b)
    (hx : x ∈ Set.Ico (fast q B b P i).lo (fast q B b P i).hi) :
    x/b ∈ Set.Ico w.lo w.hi := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [Set.mem_Ico,le_div_iff₀ hp,div_lt_iff₀ hp,mul_comm w.lo _,mul_comm w.hi _]
  exact ⟨h.left.trans hx.1,hx.2.trans_le h.right⟩

end Lumen.LongPortions
end
