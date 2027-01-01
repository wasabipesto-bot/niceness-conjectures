import ParentAreaTile

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentArea
open Finset Real MeasureTheory Lumen.PolyTest Lumen.ProductTest Lumen.Parent
open Lumen.Saving Lumen.DigitCenter
open scoped BigOperators Classical
variable {P b m i d : ℕ} {N ξ c γ : ℝ} {u a : Idx} {φ : ℝ × ℝ → ℂ} {z : ℝ × ℝ}

theorem refine_side (hp : 0 < P) (hb : 0 < b) {j : ℕ} {x : ℝ} :
    x ∈ side P j ↔ ∃ r < b, x ∈ side (P*b) (r + b*j) := by
  let y := (b:ℝ)*((P:ℝ)*x-j)
  have h : 0 < (b:ℝ) := by positivity
  have hc (r : ℕ) : x ∈ side (P*b) (r+b*j) ↔ (r:ℝ) ≤ y ∧ y < r+1 := by
    rw [mem_side (Nat.mul_pos hp hb),Int.floor_eq_iff]
    unfold y
    push_cast
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]
  have e : x ∈ side P j ↔ 0 ≤ y ∧ y < b := by
    rw [mem_side hp,Int.floor_eq_iff,Int.cast_natCast]
    unfold y
    rw [mul_nonneg_iff_of_pos_left h,mul_lt_iff_lt_one_right h]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]
  simp_rw [hc,e]
  constructor
  · intro hy
    exact ⟨⌊y⌋₊,Nat.cast_lt (α:=ℝ) |>.mp ((Nat.floor_le hy.1).trans_lt hy.2),
      Nat.floor_le hy.1,Nat.lt_floor_add_one _⟩
  · rintro ⟨r,hr,h1,h2⟩
    exact ⟨(Nat.cast_nonneg r).trans h1,h2.trans_le (by exact_mod_cast hr)⟩

theorem partition (hp : 0 < P) (hb : 0 < b) (u : Idx) :
    tile P u = ⋃ a ∈ nodes b, tile (P*b) (combine b u a) := by
  ext z
  rw [Set.mem_iUnion₂,tile,Set.mem_prod,refine_side hp hb,refine_side hp hb]
  constructor
  · rintro ⟨⟨r,hr,hx⟩,s,hs,hy⟩
    exact ⟨(r,s),mem_product.mpr ⟨mem_range.mpr hr,mem_range.mpr hs⟩,hx,hy⟩
  · rintro ⟨a,ha,hx,hy⟩
    exact ⟨⟨a.1,mem_range.mp (mem_product.mp ha).1,hx⟩,
      ⟨a.2,mem_range.mp (mem_product.mp ha).2,hy⟩⟩

theorem separate (hp : 0 < P) (hb : 0 < b) (u : Idx) :
    (↑(nodes b) : Set Idx).PairwiseDisjoint (fun a => tile (P*b) (combine b u a)) := by
  intro a _ r _ hne
  apply Set.disjoint_left.mpr
  intro z ha hr
  have he := (addressed (Nat.mul_pos hp hb) ha).symm.trans (addressed (Nat.mul_pos hp hb) hr)
  apply hne
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst he))
    (Nat.add_right_cancel (congrArg Prod.snd he))

end Lumen.ParentArea
end
