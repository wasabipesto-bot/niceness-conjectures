import Compare

/- Contributor: Lumen, model GPT-6
   The starting point on each line may depend on its direction. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

variable {W J U T I : Type} [Fintype W] [Fintype J] [Fintype U] [Fintype T] [Fintype I]
  [AddCommGroup W] [AddCommGroup J] [AddCommGroup U] [AddCommGroup T]

def covers (r : T →+ W) (δ : J → W) :=
  ∀ w, ∃ b, ∀ a, ∃ t, w + δ a = δ (b + a) + r t

theorem flat (r : T →+ W) (δ : J → W) (h : covers r δ) (f : W → ℂ) (w : W) :
    (𝔼 a, avg r f (w + δ a)) = 𝔼 x, f x := by
  have eq (v : W) : (𝔼 a, avg r f (v + δ a)) = 𝔼 a, avg r f (δ a) := by
    obtain ⟨b, hb⟩ := h v
    apply Fintype.expect_equiv (Equiv.addLeft b)
    intro a
    obtain ⟨t, ht⟩ := hb a
    rw [ht, translate]
    rfl
  calc
    _ = 𝔼 v : W, 𝔼 a, avg r f (v + δ a) := by simp_rw [eq, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      have ht (a : J) (t : T) : (𝔼 v, f (v + δ a + r t)) = 𝔼 x, f x := by
        apply Fintype.expect_equiv (Equiv.addRight (δ a + r t))
        intro v
        simp [add_assoc]
      have ha (a : J) : (𝔼 v, avg r f (v + δ a)) = 𝔼 x, f x := by
        unfold avg
        rw [expect_comm]
        simp only [ht, Fintype.expect_const]
      simp only [ha, Fintype.expect_const]

theorem centered (r : T →+ W) (δ : J → W) (h : covers r δ) (d : U →+ W)
    (f : W → ℂ) (w : W) :
    (𝔼 a, avg d (residual r f) (w + δ a)) =
      (𝔼 a, avg d f (w + δ a)) - 𝔼 x, f x := by
  have he : (𝔼 a, 𝔼 z, avg r f (w + δ a + d z)) = 𝔼 x, f x := by
    rw [expect_comm]
    have hz (z : U) : (𝔼 a, avg r f (w + δ a + d z)) = 𝔼 x, f x := by
      simp_rw [add_right_comm w (δ _) (d z)]
      exact flat r δ h f _
    simp only [hz, Fintype.expect_const]
  simp only [residual, avg, Pi.sub_apply, expect_sub_distrib]
  rw [show (𝔼 a, 𝔼 z, 𝔼 t, f (w + δ a + d z + r t)) = _ from he]

omit [AddCommGroup J] in
theorem restriction (δ : J → W) (hd : Function.Injective δ) (w : W) (q : W → ℝ)
    (hq : ∀ x, 0 ≤ q x) [Nonempty J] :
    (𝔼 a, q (w + δ a)) ≤
      (Fintype.card W : ℝ) / Fintype.card J * (𝔼 x, q x) := by
  classical
  have hi : Function.Injective (fun a => w + δ a) :=
    fun _ _ he => hd (add_left_cancel he)
  have he : (∑ a, q (w + δ a)) ≤ ∑ x, q x :=
    sum_le_sum_of_injOn (fun a => w + δ a) hi.injOn
      (subset_univ _) (fun _ _ => le_rfl) (fun x _ _ => hq x)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ]
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) _)).trans ?_
  have hw : (Fintype.card W : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, mul_comm (Fintype.card W : ℝ), mul_div_mul_right _ _ hw]

/-- If hitting the target implies hitting an enlarged test after each small
translation, the mean hit rate is bounded even at arbitrary intercepts. -/
theorem spread [Nonempty I] (d : I → U →+ W) (r : T →+ W)
    (h : ∀ i j, i ≠ j → ∀ a, ∃ x y, r a = d i x + d j y)
    (δ : J → W) (hd : Function.Injective δ) (hc : covers r δ)
    (w : I → W) (f : W → ℂ) (hit : I → U → ℝ)
    (hh : ∀ i z a, hit i z ≤ (f (w i + δ a + d i z)).re) :
    (𝔼 i, 𝔼 z, hit i z) ≤ (𝔼 x, f x).re +
      Real.sqrt ((Fintype.card W : ℝ) / Fintype.card J *
        ((𝔼 x, ‖f x‖^2) / Fintype.card I)) := by
  let F := fun i => avg (d i) (residual r f)
  let Y := fun i => 𝔼 a, F i (w i + δ a)
  have hm : ‖𝔼 i, Y i‖^2 ≤ (Fintype.card W : ℝ) / Fintype.card J *
      ((𝔼 x, ‖f x‖^2) / Fintype.card I) := by
    refine (jensen _).trans ?_
    have hi (i : I) : ‖Y i‖^2 ≤ (Fintype.card W : ℝ) / Fintype.card J *
        (𝔼 x, ‖F i x‖^2) :=
      (jensen _).trans (restriction δ hd (w i) (fun x => ‖F i x‖^2) (fun _ => sq_nonneg _))
    refine (expect_le_expect (fun i _ => hi i)).trans ?_
    rw [← mul_expect, expect_eq_sum_div_card, card_univ]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (localized d r h f)
      (by positivity)) (by positivity)
  have re {α : Type} [Fintype α] (g : α → ℂ) :
      (𝔼 i, g i).re = 𝔼 i, (g i).re := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]
  have hy : ‖𝔼 i, Y i‖ ≤ _ := (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hm)).mpr hm
  apply le_trans _ (add_le_add le_rfl ((Complex.re_le_norm _).trans hy))
  rw [re Y, ← Fintype.expect_const (ι := I) (𝔼 x, f x).re, ← expect_add_distrib]
  apply expect_le_expect
  intro i _
  dsimp only [Y, F]
  rw [centered r δ hc, Complex.sub_re, add_sub_cancel, re]
  refine le_expect univ_nonempty ?_
  intro a _
  unfold avg
  rw [re]
  exact expect_le_expect fun z _ => hh i z a

end Lumen.Energy
