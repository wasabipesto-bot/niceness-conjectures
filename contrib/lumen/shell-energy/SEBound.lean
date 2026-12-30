import SEFactors

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ShellEnergy
open Finset Real Lumen.Intervals Lumen.NearVertex
open scoped BigOperators Classical
variable {K m : ℕ} {D Q R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

theorem exists_root (x : ℝ) : ∃ d : ℝ, 0 ≤ d ∧ d^3 = max x 0 := by
  let b := max x 1
  have h : 1 ≤ b := le_max_right _ _
  have hb : 0 ≤ b := zero_le_one.trans h
  have he : b ≤ b^3 := by
    simpa using pow_le_pow_right₀ h (show 1 ≤ (3:ℕ) by decide)
  have hx : max x 0 ≤ b^3 := (max_le (le_max_left _ _) hb).trans he
  obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc hb
    (continuous_pow 3).continuousOn (show max x 0 ∈ Set.Icc ((0:ℝ)^3) (b^3) from
      ⟨by simp,hx⟩)
  exact ⟨d,hd.1,hd'⟩

/-- Nonnegative cube root on nonnegative arguments, zero on negative ones. -/
def root (x : ℝ) : ℝ := Classical.choose (exists_root x)

theorem root_nonneg (x : ℝ) : 0 ≤ root x := (Classical.choose_spec (exists_root x)).1

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (root x)^3 = x :=
  (Classical.choose_spec (exists_root x)).2.trans (max_eq_left hx)

theorem root_pos {x : ℝ} (hx : 0 < x) : 0 < root x := by
  apply lt_of_le_of_ne (root_nonneg x)
  intro he
  have h := root_cube hx.le
  rw [← he,zero_pow (by decide : 3 ≠ 0)] at h
  exact hx.ne h

theorem root_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root x ≤ root y := by
  by_contra! hh
  have he := pow_lt_pow_left₀ hh (root_nonneg y) (by decide : 3 ≠ 0)
  rw [root_cube hx,root_cube (hx.trans h)] at he
  exact h.not_gt he

theorem root_le_self {x : ℝ} (hx : 1 ≤ x) : root x ≤ x := by
  by_contra! h
  have hp := zero_le_one.trans hx
  have ht : x ≤ x^3 := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ (3:ℕ) by decide)
  have he := pow_lt_pow_left₀ h hp (by decide : 3 ≠ 0)
  rw [root_cube hp] at he
  exact ht.not_gt he

structure Grid (m : ℕ) (R N w : ℝ) : Prop where
  hr : 0 < R
  hn : 0 < N
  hw : 0 < w
  hm : (m:ℝ)*w = 1/4
  hnw : 2 ≤ N*w
  hb : R/N ≤ 1

/-- A single short-window condition gives all the finite scale inequalities. -/
theorem data_of_short (g : Grid m R N w) (hk : 0 < K) (hs : 24*(K:ℝ)*w ≤ 1) :
    Data m K R N w (root K) (root R) := by
  have hn := g.hn
  have hr := g.hr
  have hw := g.hw
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K := by exact_mod_cast hk
  have hb := div_pos hr hn
  have hw' : w ≤ 1/4 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hk' hw.le]
  have h1 : 24*(R/N)*K*w ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hs hb.le,g.hb]
  have h2 : R*K/N^2 ≤ 1/4 := by
    have he : (R*K/N^2)*(N*w) = R/N*K*w := by field_simp
    apply le_of_mul_le_mul_right _ (mul_pos hn hw)
    linarith only [he,h1,g.hnw]
  have h3 : (R/N)*w*(16*K) ≤ 1 := by linarith only [h1]
  refine ⟨⟨hr,hn,hw,hk0,g.hm,g.hnw,h2,h3⟩,g.hb,root_cube hk0.le,root_cube hr.le,?_,?_⟩
  · refine le_min ?_ ((le_div_iff₀ (root_pos hk0)).mpr ?_)
    · have h4 : 24*(K:ℝ)*w^2 ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_right hs hw.le,hw']
      linarith only [mul_le_mul_of_nonneg_left h4 hb.le]
    · have h4 : root K*w ≤ 1 := by
        linarith only [hs,mul_le_mul_of_nonneg_right (root_le_self hk') hw.le]
      linarith only [h4,mul_le_mul_of_nonneg_right h1 (mul_nonneg (root_nonneg K) hw.le)]
  · linarith only [hw',mul_le_mul_of_nonneg_right h1 hw.le]

theorem short_shell (g : Grid m R N w) (hk : 0 < K) (hs : 24*(K:ℝ)*w ≤ 1)
    (hS : S ⊆ band K) (ξ : ℝ) :
    mass m R N ξ w S ≤ K * rate m R w (root K) (root R) :=
  shell_mass (data_of_short g hk hs) hS ξ

def clipped (K L : ℕ) := (band K).filter fun p => height p ≤ (L:ℤ)

theorem mem_clipped {L : ℕ} : p ∈ clipped K L ↔
    ((K:ℤ) ≤ height p ∧ height p < 2*(K:ℤ)) ∧ height p ≤ (L:ℤ) := by
  rw [clipped,mem_filter,mem_band]

theorem clipped_bound (g : Grid m R N w) (hk : 0 < K) (hs : 24*(K:ℝ)*w ≤ 1)
    (L : ℕ) (ξ : ℝ) :
    mass m R N ξ w (clipped K L) ≤ K * rate m R w (root K) (root R) :=
  short_shell g hk hs (filter_subset _ _) ξ

end Lumen.ShellEnergy
end
