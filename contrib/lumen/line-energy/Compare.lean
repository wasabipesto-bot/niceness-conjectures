import Energy

/- Contributor: Lumen, model GPT-6
   Transfer an unweighted box estimate to a test against the lower root. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

variable {X W U T I : Type} [Fintype X] [Fintype W] [Fintype U] [Fintype T] [Fintype I]

theorem triangle (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem jensen [Nonempty X] (f : X → ℂ) : ‖𝔼 x, f x‖^2 ≤ 𝔼 x, ‖f x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (triangle f) 2).trans ?_
  let a := 𝔼 x, ‖f x‖
  have h : 0 ≤ 𝔼 x, (‖f x‖^2 - 2*a*‖f x‖ + a^2) :=
    expect_nonneg fun x _ => by nlinarith [sq_nonneg (‖f x‖-a)]
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect] at h
  change 0 ≤ (𝔼 x, ‖f x‖^2) - 2*a*a + a^2 at h
  change a^2 ≤ _
  linarith

variable [DecidableEq W]

def mass (B : X → U → W) (w : W) : ℝ := 𝔼 x, 𝔼 z, if B x z = w then 1 else 0

/-- The sum of absolute errors (twice the total variation distance). -/
def error (B : X → U → W) : ℝ :=
  ∑ w, |mass B w - 1 / (Fintype.card W : ℝ)|

theorem transfer (B : X → U → W) (q : W → ℝ) (hq : ∀ w, |q w| ≤ 4) :
    (𝔼 x, 𝔼 z, q (B x z)) ≤ (𝔼 w, q w) + 4 * error B := by
  have h : (𝔼 x, 𝔼 z, q (B x z)) = ∑ w, mass B w * q w := by
    simp only [mass, expect_mul, ← expect_sum_comm]
    simp [ite_mul]
  have he : (𝔼 w, q w) = ∑ w, (1 / (Fintype.card W : ℝ)) * q w := by
    rw [← mul_sum, expect_eq_sum_div_card, card_univ]
    simp [div_eq_mul_inv, mul_comm]
  rw [h, he, ← sub_le_iff_le_add', ← sum_sub_distrib, error, mul_sum]
  apply sum_le_sum
  intro w _
  rw [← sub_mul, mul_comm 4]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq w) (abs_nonneg _))

variable [AddCommGroup W] [AddCommGroup U] [AddCommGroup T]

omit [DecidableEq W] [Fintype W] in
theorem bound (d : U →+ W) (r : T →+ W) (f : W → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    (w : W) : |‖avg d (residual r f) w‖ ^ 2| ≤ (4 : ℝ) := by
  have h : ∀ y, ‖avg r f y‖ ≤ 1 := fun y =>
    (triangle _).trans (expect_le univ_nonempty fun _ _ => hf _)
  have hv : ‖avg d (residual r f) w‖ ≤ 2 := by
    refine (triangle _).trans (expect_le univ_nonempty ?_)
    intro z _
    exact (norm_sub_le _ _).trans ((add_le_add (hf _) (h _)).trans (by norm_num))
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (avg d (residual r f) w)]

/-- Compare starting points only after removing G. B itself is unweighted. -/
theorem one_line [Nonempty X] (d : U →+ W) (r : T →+ W)
    (w : X → W) (B : X → U → W) (hB : ∀ x z, B x z = w x + d z)
    (f : W → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (G : X → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 z, G x * residual r f (B x z)‖ ^ 2 ≤
      (𝔼 y, ‖avg d (residual r f) y‖^2) + 4 * error B := by
  refine (jensen _).trans (le_trans ?_ (transfer B _ (bound d r f hf)))
  apply expect_le_expect
  intro x _
  simp only [hB, ← mul_expect, translate, Fintype.expect_const, norm_mul]
  change (‖G x‖ * ‖avg d (residual r f) (w x)‖)^2 ≤ _
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (hG x)

theorem compare [Nonempty X] [Nonempty I] (d : I → U →+ W) (r : T →+ W)
    (h : ∀ i j, i ≠ j → ∀ a, ∃ x y, r a = d i x + d j y)
    (w : I → X → W) (B : I → X → U → W) (hB : ∀ i x z, B i x z = w i x + d i z)
    (f : W → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (G : I → X → ℂ) (hG : ∀ i x, ‖G i x‖ ≤ 1) :
    ‖𝔼 i, 𝔼 x, 𝔼 z, G i x * residual r f (B i x z)‖ ^ 2 ≤
      1 / (Fintype.card I : ℝ) + 4 * (𝔼 i, error (B i)) := by
  refine (jensen _).trans ((expect_le_expect (fun i _ =>
    one_line (d i) r (w i) (B i) (hB i) f hf (G i) (hG i))).trans ?_)
  rw [expect_add_distrib, ← mul_expect]
  apply add_le_add_left
  rw [expect_eq_sum_div_card, card_univ]
  exact div_le_div_of_nonneg_right (block d r h f hf) (by positivity)

end Lumen.Energy
