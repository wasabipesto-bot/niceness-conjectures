import PIAll

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstLevel
open Finset Real Lumen.KL Lumen.ParentPhases Lumen.PhaseIntervals
open scoped Classical ComplexConjugate
variable {q A b h σ t l : ℝ} {n T : ℕ}

structure Window (A b : ℝ) (n : ℕ) : Prop where
  size : 1 ≤ b
  lo : b/8 ≤ A
  hi : point A 1 (n-1) ≤ b

def sample (q A b : ℝ) (j : ℕ) := b*((A+j)/b)^q

theorem sized (z : Window A b n) : ((n-1:ℕ):ℝ) ≤ b := by
  have hh := z.hi
  rw [point,mul_one] at hh
  linarith only [hh,z.lo,z.size]

theorem population (z : Window A b n) (hb : 8 ≤ b) : (n:ℝ) ≤ b := by
  have hh := z.hi
  rw [point,mul_one] at hh
  have he : (n:ℝ) ≤ ((n-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show n ≤ n-1+1 by omega)
  linarith only [hh,z.lo,hb,he]

theorem domain_at (z : Window A b n) (ht : t ∈ Set.Icc A (point A 1 (n-1))) :
    coord 1 b 0 t ∈ domain := by
  have hb : 0 < b := zero_lt_one.trans_le z.size
  rw [coord,zero_div,add_zero,domain,Set.mem_Icc,le_div_iff₀ hb,div_le_iff₀ hb]
  constructor <;> linarith only [z.lo,z.hi,ht.1,ht.2]

theorem curved_mode {g u v : ℝ → ℝ} (z : Window A b n)
    (hc : Curved g u v) (hh : 0 < |h|) :
    ‖∑ j ∈ range n, wave (phase g 1 b h 0 (point A 1 j))‖ ≤
      4*80*b*√(|h| /b/5) + 9/√(|h| /b/5) := by
  have hb := zero_lt_one.trans_le z.size
  have move := fun {t} (ht : t ∈ Set.Icc A (point A 1 (n-1))) =>
    along hb hc h (domain_at z ht)
  have bound (t : ℝ) (ht : t ∈ between A 1 n) :
      |h| /b/5 ≤ |Lumen.ParentPhases.bend v 1 b h 0 t| ∧ |Lumen.ParentPhases.bend v 1 b h 0 t| ≤ 80*(|h| /b/5) := by
    obtain ⟨hl,hu⟩ := hc.bounds _ (domain_at z (Set.Ioo_subset_Icc_self ht))
    rw [Lumen.ParentPhases.bend,mul_one,abs_mul,abs_div,abs_of_pos hb,abs_of_nonneg (by linarith only [hl] :
      0 ≤ v (coord 1 b 0 t))]
    have he : 0 ≤ |h| /b := by positivity
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl he,mul_le_mul_of_nonneg_left hu he]
  exact Lumen.Second.second_derivative (C:=80) (μ:=|h| /b/5) (by positivity)
    (by norm_num) z.size (sized z)
    (fun _ ht => (move ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (move (Set.Ioo_subset_Icc_self ht)).1)
    (fun _ ht => (move (Set.Ioo_subset_Icc_self ht)).2)
    (fun _ ht => (bound _ ht).1) (fun _ ht => (bound _ ht).2)

end Lumen.FirstLevel
end
