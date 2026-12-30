import FJQuadratic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

variable {β ρ : ℝ} {v : ℤ} {J : ℕ}

/-- The argument of the distance to the nearest integer in (3). -/
def vertex (β : ℝ) (v u : ℤ) := β*(u:ℝ)^2/(3*v)

theorem interval_hits (J : ℕ) (β ρ : ℝ) (v : ℤ) :
    #(hits (Icc (-(J:ℤ)) J) (vertex β v) ρ) =
    #(hits (range (2*J+1)) (quadratic (β/(3*v)) (-(J:ℝ))) ρ) := by
  have he (u : ℤ) (j : ℕ) (hj : (j:ℤ) = u+J) :
      quadratic (β/(3*v)) (-(J:ℝ)) j = vertex β v u := by
    rw [quadratic,vertex,← Int.cast_natCast j,hj,Int.cast_add,Int.cast_natCast]
    ring
  refine card_bij' (fun u _ => (u+J).toNat) (fun j _ => (j:ℤ)-J) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [he u _ (by omega)]
    exact h2
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have h3 := mem_range.mp h1
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    rw [← he _ j (by omega)]
    exact h2
  · intro u hu
    have h1 := (mem_Icc.mp (mem_filter.mp hu).1).1
    omega
  · intro j _
    omega

/-- Fix v and count any subfamily of |u| ≤ J using the full interval. -/
theorem vertex_count (hJ : 0 < J) (hb : 0 < β) (hv : v ≠ 0)
    (hp : 0 < H) (hr : ρ ≤ 1/(2*H)) {s : Finset ℤ}
    (hs : ∀ u ∈ s, |u| ≤ J ∧ Near ρ (vertex β v u)) :
    (#s:ℝ) ≤ cost (2*J+1) H (2*J) (2*β/(3*|(v:ℝ)|)) := by
  have ht : s ⊆ hits (Icc (-(J:ℤ)) J) (vertex β v) ρ := by
    intro u hu
    exact mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (hs u hu).1),(hs u hu).2⟩
  have h1 := (card_le_card ht).trans_eq (interval_hits J β ρ v)
  have ha : β/(3*v:ℝ) ≠ 0 :=
    div_ne_zero hb.ne' (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hv))
  have hm : (1:ℝ) ≤ 2*J := by exact_mod_cast (show 1 ≤ 2*J by omega)
  have hn : ((2*J+1-1:ℕ):ℝ) ≤ 2*J := by simp
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [show 2*β/(3*|(v:ℝ)|) = 2*|β/(3*v:ℝ)| by
    rw [abs_div,abs_mul,abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ)<3),mul_div_assoc]]
  exact quadratic_count ha hp hr hm hn _

end Lumen.Fejer
end
