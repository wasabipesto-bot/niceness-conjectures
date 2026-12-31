import DCResidual

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

theorem repeat_value (hp : 0 < P) (hr : 0 < r) (ht : Flat P φ)
    (hu : u ∈ nodes P) (hj : j ∈ nodes r) :
    φ (point (P*r) (combine r u j)) = φ (point P u) := by
  refine ht _ _ (node_in (combine_mem hu hj)) (node_in hu) ?_ ?_
  · simp only [point,combine]
    rw [floor_at hp hr _ (mem_range.mp (mem_product.mp hj).1),
      mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0),Int.floor_natCast]
  · simp only [point,combine]
    rw [floor_at hp hr _ (mem_range.mp (mem_product.mp hj).2),
      mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0),Int.floor_natCast]

theorem nested (b r : ℕ) (u a j : Idx) :
    combine (b*r) u (combine r a j) = combine r (combine b u a) j := by
  ext <;> simp only [combine] <;> ring

theorem sample (hp : 0 < P) (hb : 0 < b) (hr : 0 < r)
    (ht : Flat (P*b) φ) (hu : u ∈ nodes P) (ha : a ∈ nodes b) (hj : j ∈ nodes r) :
    residual P b φ (point (P*(b*r)) (combine (b*r) u (combine r a j))) =
      child P b φ u a - average P b φ u := by
  rw [nested,← mul_assoc,repeat_value (by positivity) hr (flat hb ht) (combine_mem hu ha) hj]
  simp only [residual,node_in (combine_mem hu ha),↓reduceIte,address_at hp hb u ha,child]

/-- All children occur with exactly the same multiplicity. -/
theorem parent_sum (hp : 0 < P) (hb : 0 < b) (hr : 0 < r) (ht : Flat (P*b) φ)
    (hu : u ∈ nodes P) {A : Type*} [AddCommMonoid A] (G : ℂ → A) :
    (∑ j ∈ nodes (b*r), G (residual P b φ (point (P*(b*r)) (combine (b*r) u j)))) =
      #(nodes r) • ∑ a ∈ nodes b, G (child P b φ u a - average P b φ u) := by
  rw [Parent.group b r hr,Finset.smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_const]
  exact sum_congr rfl fun j hj => congrArg G (sample hp hb hr ht hu ha hj)

theorem child_sum (P : ℕ) (hb : 0 < b) (φ : ℝ × ℝ → ℂ) (u : Idx) :
    (∑ a ∈ nodes b, child P b φ u a) = (#(nodes b):ℂ) * average P b φ u := by
  have hc : (#(nodes b):ℂ) = (b:ℂ)^2 := by simp [nodes,card_product,sq]
  rw [hc,average,mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hb.ne'))]

theorem centered (hp : 0 < P) (hb : 0 < b) (hr : 0 < r) (ht : Flat (P*b) φ) :
    Centered P (b*r) (residual P b φ) := by
  intro u hu
  have he := parent_sum hp hb hr ht hu (fun x => x)
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,child_sum P hb,sub_self,mul_zero]

end Lumen.DigitCenter
end
