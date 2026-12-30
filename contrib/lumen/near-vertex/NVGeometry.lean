import NVGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

def center (u v : ℤ) := -(u:ℝ)/(3*v)

def argument (β : ℝ) (u v : ℤ) := β*(u:ℝ)^2/(3*v)

def Resonance (β δ : ℝ) (u v : ℤ) :=
  ∃ z : ℤ, |argument β u v - z| ≤ 2*δ

def Close (s : Finset ℤ) (ξ N w : ℝ) (u v : ℤ) :=
  ∀ j ∈ s, |sample ξ N j - center u v| ≤ 2*w

theorem close_span {l r : ℤ} {t : ℝ} (hc : Close s ξ N w u v)
    (hl : l ∈ s) (hr : r ∈ s) (ht : t ∈ Set.Ioo (sample ξ N l) (sample ξ N r)) :
    |t - center u v| ≤ 2*w := by
  rw [abs_le]
  obtain ⟨h1,h2⟩ := ht
  constructor <;> linarith only [h1,h2,(abs_le.mp (hc l hl)).1,(abs_le.mp (hc r hr)).2]

theorem bend_eq (hv : v ≠ 0) (u : ℤ) (t : ℝ) :
    bend u v t = 6*v*(t-center u v) := by
  have h : (v:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv
  unfold bend center
  field_simp
  ring

theorem bend_abs (hv : v ≠ 0) (u : ℤ) (t : ℝ) :
    |bend u v t| = 6*|(v:ℝ)| * |t-center u v| := by
  rw [bend_eq hv,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]

/-- Derivative in index units, with the signed quadratic remainder. -/
theorem speed_eq (hv : v ≠ 0) (u : ℤ) (β t : ℝ) :
    speed β u v t = -argument β u v + 3*β*v*(t-center u v)^2 := by
  have h : (v:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv
  unfold speed center argument
  field_simp
  ring

theorem speed_error {β t : ℝ} (hb : 0 ≤ β) (hv : v ≠ 0)
    (hu : |(v:ℝ)| ≤ 2*K) (ht : |t-center u v| ≤ 2*w) :
    |speed β u v t - (-argument β u v)| ≤ 24*β*K*w^2 := by
  rw [speed_eq hv,add_sub_cancel_left,abs_mul,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_nonneg hb,abs_pow]
  calc
    _ ≤ 3*β*(2*K)*(2*w)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity)
        (mul_nonneg (by positivity) ((abs_nonneg _).trans hu))
    _ = _ := by ring

/-- The strict complement of (3) picks one common strip, and in
particular cannot occur at δ ≥ 1/4. -/
theorem strip {β : ℝ} (ho : ¬Resonance β δ u v) :
    δ < 1/4 ∧ ∃ b : ℤ, (b:ℝ)+2*δ < -argument β u v ∧
      -argument β u v < b+1-2*δ := by
  let x := argument β u v
  let b := ⌊-x⌋
  have h1 : (b:ℝ) ≤ -x := Int.floor_le _
  have h2 : -x < b+1 := Int.lt_floor_add_one _
  have h (z : ℤ) : 2*δ < |x-z| := lt_of_not_ge (fun hz => ho ⟨z,hz⟩)
  have hl := h (-b)
  have hr := h (-(b+1))
  push_cast at hl hr
  rw [abs_of_nonpos (by linarith only [h1])] at hl
  rw [abs_of_nonneg (by linarith only [h2])] at hr
  change δ < 1/4 ∧ ∃ b : ℤ, (b:ℝ)+2*δ < -x ∧ -x < b+1-2*δ
  exact ⟨by linarith only [hl,hr],b,by linarith only [hl],by linarith only [hr]⟩

theorem bend_sign {I : Set ℝ} (hv : v ≠ 0)
    (hs : (∀ t ∈ I, t ≤ center u v) ∨ (∀ t ∈ I, center u v ≤ t)) :
    (∀ t ∈ I, 0 ≤ bend u v t) ∨ (∀ t ∈ I, bend u v t ≤ 0) := by
  rcases le_total 0 (6*v:ℝ) with h | h <;> rcases hs with hl | hr
  · right
    intro t ht
    rw [bend_eq hv]
    exact mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (hl t ht))
  · left
    intro t ht
    rw [bend_eq hv]
    exact mul_nonneg h (sub_nonneg.mpr (hr t ht))
  · left
    intro t ht
    rw [bend_eq hv]
    exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hl t ht))
  · right
    intro t ht
    rw [bend_eq hv]
    exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hr t ht))

end Lumen.NearVertex
end
