import FJLower
import FJExpansion

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

variable {ι : Type*} {s t : Finset ι} {f : ι → ℝ} {ρ : ℝ}

def moment (s : Finset ι) (f : ι → ℝ) (h : ℕ) :=
  ∑ i ∈ s, wave (h * f i)

def hits (s : Finset ι) (f : ι → ℝ) (ρ : ℝ) :=
  s.filter fun i => Near ρ (f i)

theorem total (hp : 0 < H) (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ‖block H (f i)‖^2) =
      #s * (H:ℝ) + 2 * ∑ h ∈ Ico 1 H, ((H:ℝ)-h) * (moment s f h).re := by
  simp_rw [expansion hp, moment, Complex.re_sum]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_comm (s:=s)]
  simp_rw [mul_sum]

/-- Only members of t need lie in the small interval. The Fourier
sums can be taken over a larger, more convenient family s. -/
theorem weighted (hp : 0 < H) (ht : t ⊆ s)
    (hx : ∀ i ∈ t, Near (1/(2*H)) (f i)) :
    (#t:ℝ) * ((4/π^2)*H*H) ≤
      #s * (H:ℝ) + 2 * ∑ h ∈ Ico 1 H, ((H:ℝ)-h) * (moment s f h).re := by
  rw [← total hp]
  calc
    _ = ∑ _i ∈ t, (4/π^2)*H*H := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ t, ‖block H (f i)‖^2 := by
      refine sum_le_sum fun i hi => ?_
      exact (le_div_iff₀ (show 0 < (H:ℝ) by exact_mod_cast hp)).mp
        (kernel_lower hp (hx i hi))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)

theorem count_subset (hp : 0 < H) (ht : t ⊆ s)
    (hx : ∀ i ∈ t, Near (1/(2*H)) (f i)) :
    (#t:ℝ) ≤ π^2 / (4*H) * (#s + 2 * ∑ h ∈ Ico 1 H, ‖moment s f h‖) := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have hsum : (∑ h ∈ Ico 1 H, ((H:ℝ)-h) * (moment s f h).re) ≤
      H * ∑ h ∈ Ico 1 H, ‖moment s f h‖ := by
    rw [mul_sum]
    refine sum_le_sum fun h hm => ?_
    have hl : (h:ℝ) ≤ H := Nat.cast_le.mpr (mem_Ico.mp hm).2.le
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sub_nonneg.mpr hl)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg h)) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < (4/π^2)*H*H by positivity)
  refine (weighted hp ht hx).trans ?_
  rw [show π^2 / (4*H) * ((#s:ℝ) + 2 * ∑ h ∈ Ico 1 H, ‖moment s f h‖) *
       (4/π^2*H*H) = #s*(H:ℝ) + 2 * (H * ∑ h ∈ Ico 1 H, ‖moment s f h‖)
       by field_simp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by norm_num))

theorem count (hp : 0 < H) (hr : ρ ≤ 1/(2*H)) (s : Finset ι) (f : ι → ℝ) :
    (#(hits s f ρ):ℝ) ≤ π^2 / (4*H) * (#s + 2 * ∑ h ∈ Ico 1 H, ‖moment s f h‖) := by
  apply count_subset hp (filter_subset _ _)
  intro i hi
  obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
  exact ⟨z,hz.trans hr⟩

end Lumen.Fejer
end
