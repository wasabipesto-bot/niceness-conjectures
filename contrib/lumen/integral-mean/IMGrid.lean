import IMSquare

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralMean
open Finset Real MeasureTheory Lumen.PolyTest Lumen.Saving Lumen.ShellEnergy
open Lumen.KL (wave wave_add wave_int)
open scoped BigOperators Classical
variable {q L M i b d : ℕ} {N ξ c γ : ℝ} {p k : ℤ × ℤ}

theorem grid_sum (hq : L < q) (hp : p ∈ box (L+1)) :
    ∑ j ∈ nodes q, character p (point q j) = if p = (0,0) then (q:ℂ)^2 else 0 := by
  by_cases h : p = (0,0)
  · subst p
    simp [char_zero,nodes,card_product,sq]
  rw [ite_eq_right h,char_grid]
  obtain ⟨hx,hy⟩ := coords hp
  have he : (L:ℤ) < q := by exact_mod_cast hq
  by_cases h₁ : p.1 = 0
  · have h₂ : p.2 ≠ 0 := fun e => h (Prod.ext h₁ e)
    rw [block_zero h₂ (hy.trans_lt he),mul_zero]
  rw [block_zero h₁ (hx.trans_lt he),zero_mul]

/-- For the mean alone it suffices to exceed the degree once. -/
theorem grid_exact (hq : L < q) (a : ℤ × ℤ → ℂ) :
    quadrature q (poly L a) = mean (poly L a) := by
  have h : 0 < q := by omega
  rw [poly_mean,quadrature]
  unfold poly
  rw [sum_comm]
  have e (p : ℤ × ℤ) (hp : p ∈ box (L+1)) :
      ∑ j ∈ nodes q, a p * character p (point q j) =
        a p * (if p = (0,0) then (q:ℂ)^2 else 0) := by
    rw [← mul_sum,grid_sum hq hp]
  rw [sum_congr rfl e]
  simp [mul_ite,zero_in]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr h.ne'))

theorem aliases (hq : 0 < q) :
    quadrature q (character ((q:ℤ),0)) = 1 ∧ mean (character ((q:ℤ),0)) = 0 := by
  have e (j : ℕ × ℕ) : character ((q:ℤ),0) (point q j) = 1 := by
    simp only [character,point,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,
      mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    simpa using wave_int (j.1:ℤ)
  constructor
  · rw [quadrature]
    simp [e,nodes,card_product,sq,hq.ne']
  · simp [mode_pair,hq.ne']

theorem sharp (hq : 0 < q) :
    (∀ a, quadrature q (poly L a) = mean (poly L a)) ↔ L < q := by
  refine ⟨fun he => ?_,fun h => grid_exact h⟩
  by_contra! hle
  let p := ((q:ℤ),(0:ℤ))
  have hp : p ∈ box (L+1) := by
    rw [mem_box]
    simp [p,height]
    omega
  let a : ℤ × ℤ → ℂ := fun k => if k = p then 1 else 0
  have hpoly : poly L a = character p := by
    funext z
    simp [poly,a,ite_mul,hp]
  have hw := he a
  rw [hpoly,(aliases hq).1,(aliases hq).2] at hw
  exact one_ne_zero hw

end Lumen.IntegralMean
end
