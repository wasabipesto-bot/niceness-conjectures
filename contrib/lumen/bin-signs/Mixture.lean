import Transfer
import Mathlib.Analysis.Complex.Exponential

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

variable {X Y I : Type} {E : ℕ} {ε : ℝ}

theorem exp_cost (t w : ℝ) (hw : 0 ≤ w) :
    1 + |Real.exp (t*w) - 1| ≤ Real.exp (|t| * w) := by
  have h := Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right (le_abs_self t) hw)
  have hl := Real.add_one_le_exp (t*w)
  have hr := Real.add_one_le_exp (|t| * w)
  have hs := mul_le_mul_of_nonneg_right (neg_le_abs t) hw
  rw [neg_mul] at hs
  rcases le_total (Real.exp (t*w)) 1 with ha | ha
  · rw [abs_of_nonpos (by linarith : Real.exp (t*w) - 1 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (t*w) - 1)]
    linarith

theorem combine (z u : ℂ) (a : ℝ) {B : ℝ}
    (hz : ‖z‖^E ≤ ε) (hu : ‖u‖^E ≤ ε) (hb : 1 + |a| ≤ B) :
    ‖z + a • u‖^E ≤ B^E * ε := by
  let M := max ‖z‖ ‖u‖
  have hm : M^E ≤ ε := by
    unfold M
    rcases le_total ‖z‖ ‖u‖ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h₁ : ‖z‖ ≤ M := le_max_left _ _
  have h₂ : ‖u‖ ≤ M := le_max_right _ _
  have hn : 0 ≤ M := (norm_nonneg z).trans h₁
  have h : ‖z + a • u‖ ≤ B * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg a))).trans
      (by simpa [add_mul] using mul_le_mul_of_nonneg_right hb hn)
  refine (pow_le_pow_left₀ (norm_nonneg _) h E).trans ?_
  rw [mul_pow]
  have hb' : 0 ≤ B := by linarith [abs_nonneg a]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

def stat (s : Finset I) (w : I → ℝ) (A : I → X → Y → ℝ) (x : X) (y : Y) :=
  ∑ i ∈ s, w i * A i x y

theorem mixture (T : (X → Y → ℝ) →ₗ[ℝ] ℂ)
    (ht : ∀ (g : X → ℝ) (f : Y → ℝ), (∀ x, |g x| ≤ 1) → (∀ y, |f y| ≤ 1) →
      ‖T (fun x y => g x * f y)‖^E ≤ ε)
    (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : I → X → Y → ℝ)
    (ha : ∀ i, Sep (A i)) (hb : ∀ i x y, A i x y = 0 ∨ A i x y = 1)
    (t : ℝ) {P : X → Y → ℝ} (hp : Sep P) :
    ‖T (fun x y => P x y * Real.exp (t * stat s w A x y))‖^E ≤
      Real.exp (|t| * ∑ i ∈ s, w i)^E * ε := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simpa [stat] using hp.transfer T ht
  | @insert i s hi ih =>
    let K := fun x y => P x y * Real.exp (t * stat s w A x y)
    let L := fun x y => P x y * A i x y * Real.exp (t * stat s w A x y)
    have he : (fun x y => P x y * Real.exp (t * stat (insert i s) w A x y)) =
        K + (Real.exp (t * w i) - 1) • L := by
      funext x y
      simp only [K, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stat, sum_insert hi,
        mul_add t, Real.exp_add]
      rcases hb i x y with h | h
      · simp [h]
      · rw [h, mul_one]
        ring
    rw [he, map_add, map_smul, sum_insert hi, mul_add, Real.exp_add, mul_pow, mul_assoc]
    exact combine (T K) (T L) _ (ih hp) (ih (hp.mul (ha i))) (exp_cost t (w i) (hw i))

theorem centered (T : (X → Y → ℝ) →ₗ[ℝ] ℂ)
    (ht : ∀ (g : X → ℝ) (f : Y → ℝ), (∀ x, |g x| ≤ 1) → (∀ y, |f y| ≤ 1) →
      ‖T (fun x y => g x * f y)‖^E ≤ ε)
    (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1)
    (A : I → X → Y → ℝ)
    (ha : ∀ i, Sep (A i)) (hb : ∀ i x y, A i x y = 0 ∨ A i x y = 1)
    (t u : ℝ) (hu : |u| ≤ 1) {P : X → Y → ℝ} {B : ℝ} (hB : 0 < B)
    (hp : Sep (fun x y => P x y / B)) :
    ‖T (fun x y => P x y * Real.exp (t * (stat s w A x y - u)))‖^E ≤
      (B * Real.exp (2 * |t|))^E * ε := by
  have hε : 0 ≤ ε := le_trans (by positivity)
    (ht (fun _ => 0) (fun _ => 0) (by simp) (by simp))
  have hv := mixture T ht s w hw A ha hb t hp
  have he : (fun x y => P x y * Real.exp (t * (stat s w A x y - u))) =
      (B * Real.exp (-(t*u))) •
        (fun x y => P x y / B * Real.exp (t * stat s w A x y)) := by
    funext x y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_eq_add_neg, Real.exp_add]
    field_simp
  rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_assoc B, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le ?_) hB.le) E) hε
  have ht' : -(t*u) ≤ |t| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  linarith [mul_le_of_le_one_right (abs_nonneg t) hs]

end Lumen.Bins
end
