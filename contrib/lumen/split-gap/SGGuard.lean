import SGCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SplitGap
open Real Finset Lumen.CurvedUnits Lumen.FirstMass Lumen.FirstClean Lumen.LongPortions
open scoped Classical
variable {A B x y q u v : ℝ} {D H : Finset ℕ} {i b P Q : ℕ} {e : ℕ ⊕ ℕ} {w : Span}

structure InRange (B : ℝ) (P : ℕ) : Prop where
  low : B/8 ≤ (P:ℝ)
  high : (P:ℝ)+1 ≤ B

structure Guard (q B : ℝ) (P Q : ℕ) : Prop where
  fast : InRange B P
  slow : InRange B Q
  side : (q = 3/2 ∧ (P:ℝ)+1 ≤ B*leftEdge) ∨ (q = 2/3 ∧ B*rightEdge ≤ (P:ℝ))

theorem in_child (h : InRange B P) (hi : i < b) : InRange (b*B) (b*P+i) := by
  have hi' : (i:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hi
  constructor <;> rw [Nat.cast_add,Nat.cast_mul]
  · linarith only [Nat.cast_nonneg (α:=ℝ) i,
      mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg b)]
  linarith only [hi',mul_le_mul_of_nonneg_left h.high (Nat.cast_nonneg b)]

theorem propagate (h : Guard q B P Q) (c : Descendant q B b P Q w D H i) :
    Guard q (b*B) (b*P+i) (b*Q+Lumen.ChildMatch.label q B b P Q i) := by
  refine ⟨in_child h.fast c.first,in_child h.slow c.second,?_⟩
  rw [Nat.cast_add,Nat.cast_mul]
  rcases h.side with ⟨he,hl⟩|⟨he,hr⟩
  · have hi : (i:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt c.first
    exact Or.inl ⟨he,by linarith only [hi,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg b)]⟩
  exact Or.inr ⟨he,by linarith only [Nat.cast_nonneg (α:=ℝ) i,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b)]⟩

theorem guard_slope (h : Guard q B P Q) (hp : 0 < B)
    (hx : (P:ℝ) ≤ x) (hy : x ≤ (P:ℝ)+1) :
    Lumen.CurvedUnits.slope q (x/B) ≤ 2000/2003 := by
  have hz : x/B ∈ Lumen.ParentPhases.domain := by
    rw [Lumen.ParentPhases.domain,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [h.fast.low,h.fast.high,hx,hy]
  rcases h.side with ⟨rfl,hl⟩|⟨rfl,hr⟩
  · have he : x/B ≤ leftEdge := (div_le_iff₀ hp).mpr (by linarith only [hl,hy])
    refine ((signed_gap (Or.inl rfl) hz
      (by norm_num [Lumen.ParentPhases.domain,leftEdge]) he).1 rfl).trans ?_
    rw [leftEdge,sq_slope (by norm_num)]
    norm_num
  have he : rightEdge ≤ x/B := (le_div_iff₀ hp).mpr (by linarith only [hr,hx])
  refine ((signed_gap (Or.inr rfl) (by norm_num [Lumen.ParentPhases.domain,rightEdge])
    hz he).2.1 rfl).trans ?_
  rw [rightEdge,cb_slope (by norm_num)]
  norm_num

theorem gap1000 (h : Guard q B P Q) (hb : 100000 ≤ B) (hw : Portion q B P Q w) :
    (1000:ℝ)*(localSlope q B w+16/B) ≤ 1000-1 := by
  have hd : 16/B ≤ 16/100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
  unfold localSlope
  linarith only [hd,guard_slope h (by linarith) hw.left (hw.order.trans hw.right)]

end Lumen.SplitGap
end
