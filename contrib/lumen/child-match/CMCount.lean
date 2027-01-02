import CMLabel

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {P Q b i j r u v : ℕ} {D : Finset ℕ}

def both (q B : ℝ) (b P Q : ℕ) (D : Finset ℕ) (u v : ℕ) :=
  (kept q P B b D u v).filter fun r => label q B b P Q r ∉ D

def rejected (q B : ℝ) (b P Q : ℕ) (D : Finset ℕ) (u v : ℕ) :=
  (kept q P B b D u v).filter fun r => label q B b P Q r ∈ D

variable (c : Cover q B b P Q u v)
include c

theorem charge (hp : q*p = 1) (D : Finset ℕ) :
    #(rejected q B b P Q D u v) ≤ #(bad p Q B b D 0 b) := by
  apply card_le_card_of_injOn (label q B b P Q)
  · intro i hi
    obtain ⟨h,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,(label_spec c h).2⟩,hd,witness c hp h⟩
  intro i hi j hj
  exact injective c D (mem_filter.mp hi).1 (mem_filter.mp hj).1

theorem count (hp : q*p = 1) (D : Finset ℕ) :
    (#(kept q P B b D u v):ℝ) - #(bad p Q B b D 0 b) ≤ #(both q B b P Q D u v) := by
  have he : #(rejected q B b P Q D u v) + #(both q B b P Q D u v) = #(kept q P B b D u v) :=
    card_filter_add_card_filter_not (s:=kept q P B b D u v) (fun i => label q B b P Q i ∈ D)
  rw [sub_le_iff_le_add]
  have h := charge c hp D
  exact_mod_cast (show #(kept q P B b D u v) ≤ #(both q B b P Q D u v) + #(bad p Q B b D 0 b)
    by omega)

theorem floors (hi : i ∈ both q B b P Q D u v)
    (hx : x ∈ Set.Ico (fast q B b P i).lo (fast q B b P i).hi)
    (hy : y ∈ Set.Ico (slow q B b P i).lo (slow q B b P i).hi) :
    ⌊x⌋₊ = b*P+i ∧ ⌊y⌋₊ = b*Q + label q B b P Q i ∧
    i < b ∧ label q B b P Q i < b ∧ i ∉ D ∧ label q B b P Q i ∉ D := by
  obtain ⟨h,hd⟩ := mem_filter.mp hi
  have w := chosen c h
  have hs := label_spec c h
  obtain ⟨hr,hi',_⟩ := mem_filter.mp h
  exact ⟨(constant_digit w.fast hx).trans (digit_eq c h),
    (constant_digit w.slow hy).trans hs.1,
    lt_of_lt_of_le (mem_Ico.mp hr).2 c.last,hs.2,hi',hd⟩

end Lumen.ChildMatch
end
