import CMJoint

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D : Finset ℕ}

def cut (P b u v : ℕ) := Set.Icc (origin P b u) (origin P b v)

def Away (q B : ℝ) (b P u v K : ℕ) :=
  ∀ t ∈ cut P b u v, (K:ℝ) * Lumen.CurvedUnits.slope q (t/(b*B)) ≤ K-1

variable (c : Cover q B b P Q u v)
include c

theorem normalized (hx : x ∈ cut P b u v) : x/(b*B) ∈ segment P B := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast c.row.base
  have hB := scale_pos c.row
  have hl := hx.1
  have hh := hx.2
  unfold origin at hl hh
  rw [Lumen.SlowChildren.segment,Set.mem_Icc]
  constructor
  · field_simp
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) u]
  field_simp
  linarith only [hh,(show (v:ℝ) ≤ b by exact_mod_cast c.last)]

theorem away_of_anchor (hx : x ∈ segment P B) (he : Lumen.CurvedUnits.slope q x = a)
    (ha : (K:ℝ)*(a+16/B) ≤ K-1) : Away q B b P u v K := by
  intro t ht
  have h := (abs_le.mp (slopes_close c.row (normalized c ht) hx)).2
  rw [he] at h
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_sub_left_le h) (Nat.cast_nonneg K)) ha

theorem rises (ha : Away q B b P u v K) (hx : x ∈ cut P b u v)
    (hy : y ∈ cut P b u v) (h : x < y) :
    (K:ℝ)*(height q (b*B) y-height q (b*B) x) ≤ (K-1:ℝ)*(y-x) := by
  have sub : Set.Icc x y ⊆ cut P b u v := Set.Icc_subset_Icc hx.1 hy.2
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt (height q (b*B)) (Lumen.CurvedUnits.slope q (t/(b*B))) t := by
    have ht' := within c.row (normalized c (sub ht))
    have h0 : (0+t)/((b:ℝ)*B) ∈ Lumen.ParentPhases.domain := by rwa [zero_add]
    have h' := derivative (q:=q) (big c) h0
    rw [show graph q (b*B) 0 = height q (b*B) by funext z; simp only [graph,zero_add],
      speed,zero_add] at h'
    exact h'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (height q (b*B))
    (fun t => Lumen.CurvedUnits.slope q (t/(b*B))) h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hf := ha t (sub (Set.Ioo_subset_Icc_self ht))
  rwa [he,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr h)] at hf

end Lumen.ChildRepeats
end
