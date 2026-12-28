import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

variable {X Y U V I : Type}

/-- A finite tree of fair choices ending in products bounded by one on each side. -/
inductive Sep : (X → Y → ℝ) → Prop
  | atom (g : X → ℝ) (f : Y → ℝ) (hg : ∀ x, |g x| ≤ 1) (hf : ∀ y, |f y| ≤ 1) :
      Sep (fun x y => g x * f y)
  | half {P Q : X → Y → ℝ} (hp : Sep P) (hq : Sep Q) :
      Sep (fun x y => (P x y + Q x y) / 2)

variable {P Q : X → Y → ℝ}

theorem Sep.pull (hp : Sep P) (a : U → X) (b : V → Y) :
    Sep (fun u v => P (a u) (b v)) := by
  induction hp with
  | atom g f hg hf => exact .atom _ _ (fun u => hg (a u)) (fun v => hf (b v))
  | half _ _ ih jh => exact .half ih jh

theorem Sep.mul (hp : Sep P) (hq : Sep Q) :
    Sep (fun x y => P x y * Q x y) := by
  induction hp with
  | atom g f hg hf =>
    induction hq with
    | atom a b ha hb =>
      have h := Sep.atom (fun x => g x * a x) (fun y => f y * b y)
        (fun x => by rw [abs_mul]; simpa using mul_le_mul (hg x) (ha x) (abs_nonneg _) zero_le_one)
        (fun y => by rw [abs_mul]; simpa using mul_le_mul (hf y) (hb y) (abs_nonneg _) zero_le_one)
      convert h using 1
      funext x y
      ring
    | half _ _ ih jh =>
      convert ih.half jh using 1
      funext x y
      ring
  | half _ _ ih jh =>
    convert ih.half jh using 1
    funext x y
    ring

theorem product (s : Finset I) (K : I → X → Y → ℝ) (hK : ∀ i, Sep (K i)) :
    Sep (fun x y => ∏ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Sep.atom (fun _ : X => 1) (fun _ : Y => 1)
      (fun _ => by norm_num) (fun _ => by norm_num)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hK i).mul ih

/-- A product-test bound passes through any such tree at no extra cost. -/
theorem Sep.transfer (hp : Sep P) (T : (X → Y → ℝ) →ₗ[ℝ] ℂ) {E : ℕ} {ε : ℝ}
    (ht : ∀ (g : X → ℝ) (f : Y → ℝ), (∀ x, |g x| ≤ 1) → (∀ y, |f y| ≤ 1) →
      ‖T (fun x y => g x * f y)‖^E ≤ ε) : ‖T P‖^E ≤ ε := by
  induction hp with
  | atom g f hg hf => exact ht g f hg hf
  | @half P Q _ _ ih jh =>
    have he : (fun x y => (P x y + Q x y) / 2) = (1/2 : ℝ) • (P + Q) := by
      funext x y
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    rw [he, map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hn := norm_add_le (T P) (T Q)
    rcases le_total ‖T P‖ ‖T Q‖ with h | h
    · exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2 * ‖T P + T Q‖)
        (by linarith : 1/2 * ‖T P + T Q‖ ≤ ‖T Q‖) E).trans jh
    · exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2 * ‖T P + T Q‖)
        (by linarith : 1/2 * ‖T P + T Q‖ ≤ ‖T P‖) E).trans ih

end Lumen.Bins
end
