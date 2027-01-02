import LPChild

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.LongPortions
open Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D H : Finset ℕ} {w : Span}

theorem at_offset {n : ℕ} (p0 : Row q P B b) (hn : (P:ℝ)+n ≤ B) (hj : j ∈ range n) :
    Row q (P+j : ℕ) B b := by
  have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  rw [Nat.cast_add]
  exact ⟨p0.exponent,p0.base,p0.scale,p0.low.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    by linarith only [h,hn]⟩

theorem branching {n N T : ℕ} (D : Finset ℕ) (hp : q*p = 1)
    (hP : Row q P B b) (hf : (P:ℝ)+n ≤ B) (hQ : Row p Q B b) (hs : (Q:ℝ)+N ≤ B)
    (ht : 60000 ≤ T) (hb : (32*T^4)^5 ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ E ⊆ range n, ∃ F ⊆ range N, 2*(T:ℝ)^2*((#E:ℝ)+#F) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ k ∈ range N, k ∉ F →
      ∀ w : Span, Portion q B (P+j) (Q+k) w →
      ∀ K : ℕ, 0 < K → (K:ℝ)*(localSlope q B w + 16/B) ≤ K-1 →
      ∀ H : Finset ℕ, 1000*(K+2*#H) ≤ b →
      5/1000*(b:ℝ) ≤ (#(children q B b (P+j) (Q+k) w D H):ℝ) ∧
        ∀ i ∈ children q B b (P+j) (Q+k) w D H, Descendant q B b (P+j) (Q+k) w D H i := by
  obtain ⟨E,hE,F,hF,hc,h⟩ := survivors D hp hP hf hQ hs ht hb hd
  have hb' : 10000 ≤ b := calc
    10000 ≤ (32*1^4)^5 := by norm_num
    _ ≤ (32*T^4)^5 := by gcongr; omega
    _ ≤ b := hb
  have h4 : 4 ≤ b := by omega
  have hm : 10000 ≤ (b:ℝ)*B := by
    have he : 10000 ≤ (b:ℝ) := by exact_mod_cast hb'
    exact he.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [he,hP.scale]))
  refine ⟨E,hE,F,hF,hc,?_⟩
  intro j hj hj' k hk hk' w w0 K hK hsl H hh
  have p0 := at_offset hP hf hj
  have tr := trim w0 h4
  have c := cover w0 p0 hm tr
  obtain ⟨hz,hy,ha⟩ := reference hP.exponent w0 (scale_pos hP)
  exact ⟨h j hj hj' k hk hk' _ _ tr.ordered c _ hz hy _ ha rfl tr.length K hK hsl H hh,
    fun _ hi => descendant w0 p0 hm h4 hi⟩

end Lumen.LongPortions
end
