import PSMove

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

def InSquare (z : ℝ × ℝ) := z.1 ∈ Set.Ico (0:ℝ) 1 ∧ z.2 ∈ Set.Ico (0:ℝ) 1

def Flat (B : ℕ) (f : ℝ × ℝ → ℂ) :=
  ∀ z w, InSquare z → InSquare w →
    ⌊(B:ℝ)*z.1⌋ = ⌊(B:ℝ)*w.1⌋ → ⌊(B:ℝ)*z.2⌋ = ⌊(B:ℝ)*w.2⌋ → f z = f w

theorem node_in {j : ℕ × ℕ} (hj : j ∈ nodes q) : InSquare (point q j) := by
  have hu (a : ℕ) (ha : a ∈ range q) : (a:ℝ)/q ∈ Set.Ico (0:ℝ) 1 := by
    have ht : (a:ℝ) < q := Nat.cast_lt.mpr (mem_range.mp ha)
    exact ⟨by positivity, (div_lt_one ((Nat.cast_nonneg _).trans_lt ht)).mpr ht⟩
  exact ⟨hu _ (mem_product.mp hj).1,hu _ (mem_product.mp hj).2⟩

theorem ordinary (hb : 0 < B) (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (hs : ¬ closeTo B ρ x) (hn : ¬ Far ρ (x-y)) : |x-y| < ρ := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  unfold Far at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  rcases lt_trichotomy a 0 with h|h|h
  · have hh : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    exfalso
    apply hs
    refine ⟨0,?_⟩
    rw [Int.cast_zero,zero_div,sub_zero,abs_of_nonneg hx0]
    linarith only [hu,hh,hy1]
  · simpa [h] using ha
  · have hh : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    exfalso
    apply hs
    refine ⟨(B:ℤ),?_⟩
    rw [Int.cast_natCast,div_self (by positivity : (B:ℝ) ≠ 0),abs_of_neg (sub_neg.mpr hx1)]
    linarith only [hl,hh,hy0]

theorem same_floor (hb : 0 < B) (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (hs : ¬ closeTo B ρ x) (hn : ¬ Far ρ (x-y)) :
    ⌊(B:ℝ)*x⌋ = ⌊(B:ℝ)*y⌋ := by
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  obtain ⟨hl,hu⟩ := abs_lt.mp (ordinary hb hx hy hs hn)
  have between {u v : ℝ} (h : ⌊(B:ℝ)*u⌋ < ⌊(B:ℝ)*v⌋) :
      u < (⌊(B:ℝ)*v⌋:ℝ)/B ∧ (⌊(B:ℝ)*v⌋:ℝ)/B ≤ v := by
    rw [lt_div_iff₀ hp,div_le_iff₀ hp,mul_comm u,mul_comm v]
    refine ⟨(Int.lt_floor_add_one _).trans_le ?_,Int.floor_le _⟩
    exact_mod_cast (show ⌊(B:ℝ)*u⌋ + 1 ≤ ⌊(B:ℝ)*v⌋ from h)
  rcases lt_trichotomy ⌊(B:ℝ)*x⌋ ⌊(B:ℝ)*y⌋ with h|h|h
  · obtain ⟨h1,h2⟩ := between h
    exact False.elim (hs ⟨⌊(B:ℝ)*y⌋,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  · exact h
  · obtain ⟨h1,h2⟩ := between h
    exact False.elim (hs ⟨⌊(B:ℝ)*x⌋,abs_le.mpr ⟨by linarith,by linarith⟩⟩)

end Lumen.ProductTest
end
