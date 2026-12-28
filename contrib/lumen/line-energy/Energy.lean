import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators

/- Contributor: Lumen, model GPT-6
   Orthogonality for families of finite translation averages. -/
noncomputable section
namespace Lumen.Energy
open scoped ComplexConjugate
variable {W U T I : Type} [AddCommGroup W] [AddCommGroup U] [AddCommGroup T]
  [Fintype U] [Fintype T]

def avg (d : U →+ W) (f : W → ℂ) (w : W) := 𝔼 z, f (w + d z)

theorem translate (d : U →+ W) (f : W → ℂ) (w : W) (a : U) :
    avg d f (w + d a) = avg d f w := by
  apply Fintype.expect_equiv (Equiv.addLeft a)
  intro z
  simp [add_assoc]

theorem commute (d : U →+ W) (e : T →+ W) (f : W → ℂ) :
    avg d (avg e f) = avg e (avg d f) := by
  funext w
  unfold avg
  rw [expect_comm]
  apply expect_congr rfl
  intro t _
  apply expect_congr rfl
  intro u _
  rw [add_right_comm]

theorem fixed (d : U →+ W) (f : W → ℂ)
    (h : ∀ w a, f (w + d a) = f w) : avg d f = f := by
  funext w
  simp only [avg, h, Fintype.expect_const]

def residual (d : U →+ W) (f : W → ℂ) := f - avg d f

theorem killed (d : U →+ W) (f : W → ℂ) : avg d (residual d f) = 0 := by
  funext w
  simp only [avg, residual, Pi.sub_apply, expect_sub_distrib, Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun (fixed d (avg d f) (translate d f)).symm w)

theorem vanish (d e : U →+ W) (r : T →+ W)
    (h : ∀ a, ∃ i j, r a = d i + e j) (f : W → ℂ) :
    avg d (avg e (residual r f)) = 0 := by
  have hx : avg r (avg d (avg e (residual r f))) = avg d (avg e (residual r f)) := by
    apply fixed
    intro w a
    obtain ⟨i, j, hij⟩ := h a
    rw [hij, add_comm (d i), ← add_assoc, translate, commute d e, translate]
  rw [← hx, commute r d, commute r e, killed]
  funext w
  simp [avg]

variable [Fintype W]

def dot (f g : W → ℂ) : ℝ := 𝔼 w, (f w * conj (g w)).re

omit [AddCommGroup W] in
theorem square (f : W → ℂ) : dot f f = 𝔼 w, ‖f w‖ ^ 2 := by
  simp [dot, Complex.mul_conj, Complex.sq_norm]

omit [AddCommGroup W] in
theorem pos (f : W → ℂ) : 0 ≤ dot f f := by
  rw [square]
  exact expect_nonneg fun _ _ => sq_nonneg _

omit [AddCommGroup W] in
theorem symmetry (f g : W → ℂ) : dot f g = dot g f := by
  apply expect_congr rfl
  intro w _
  simp [Complex.mul_re, mul_comm]

omit [AddCommGroup W] in
theorem subleft (f g h : W → ℂ) : dot (f-g) h = dot f h - dot g h := by
  simp only [dot, Pi.sub_apply, sub_mul, Complex.sub_re, expect_sub_distrib]

omit [AddCommGroup W] in
theorem sumleft [Fintype I] (u : I → W → ℂ) (f : W → ℂ) :
    dot (∑ i, u i) f = ∑ i, dot (u i) f := by
  simp only [dot, Finset.sum_apply, sum_mul, Complex.re_sum, expect_sum_comm]

omit [AddCommGroup W] in
theorem expand (f g : W → ℂ) :
    dot (f-g) (f-g) = dot f f - 2 * dot g f + dot g g := by
  rw [subleft, symmetry f (f-g), symmetry g (f-g), subleft, subleft, symmetry f g]
  ring

theorem swap (d : U →+ W) (f g : W → ℂ) :
    dot (avg d f) g = dot (avg d g) f := by
  have hx (v : U → ℂ) : (𝔼 z, v z).re = 𝔼 z, (v z).re := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]
  unfold dot avg
  simp only [expect_mul, hx]
  rw [expect_comm, expect_comm (f := fun w z => (g (w + d z) * conj (f w)).re)]
  apply Fintype.expect_equiv (Equiv.neg U)
  intro z
  apply Fintype.expect_equiv (Equiv.addRight (d z))
  intro w
  simp [Complex.mul_re, mul_comm]

theorem diagonal (d : U →+ W) (f : W → ℂ) :
    dot (avg d f) (avg d f) = dot (avg d f) f := by
  rw [swap, fixed d (avg d f) (translate d f)]

theorem contraction (r : T →+ W) (f : W → ℂ) :
    dot (residual r f) (residual r f) ≤ dot f f := by
  unfold residual
  rw [expand, ← diagonal r f]
  linarith [pos (avg r f)]

omit [AddCommGroup W] in
theorem bessel [Fintype I] (u : I → W → ℂ) (f : W → ℂ)
    (h : ∀ i, dot (u i) (u i) = dot (u i) f)
    (ho : ∀ i j, i ≠ j → dot (u i) (u j) = 0) :
    ∑ i, dot (u i) (u i) ≤ dot f f := by
  classical
  have hd (i : I) : dot (u i) (∑ j, u j) = dot (u i) f := by
    rw [symmetry, sumleft, sum_eq_single i, h]
    · exact fun j _ hj => ho j i hj
    · simp
  have hx := pos (f - ∑ i, u i)
  rw [expand, sumleft, sumleft] at hx
  simp only [hd] at hx
  simp only [h]
  linarith

/-- Keep the support factor for sparse tests. -/
theorem localized [Fintype I] (d : I → U →+ W) (r : T →+ W)
    (h : ∀ i j, i ≠ j → ∀ a, ∃ x y, r a = d i x + d j y)
    (f : W → ℂ) :
    ∑ i, (𝔼 w, ‖avg (d i) (residual r f) w‖ ^ 2) ≤ 𝔼 w, ‖f w‖ ^ 2 := by
  simp_rw [← square]
  refine le_trans (bessel _ (residual r f) (fun i => diagonal (d i) _) ?_)
    (contraction r f)
  intro i j hn
  rw [swap, vanish _ _ _ (h i j hn)]
  simp [dot]

theorem block [Fintype I] (d : I → U →+ W) (r : T →+ W)
    (h : ∀ i j, i ≠ j → ∀ a, ∃ x y, r a = d i x + d j y)
    (f : W → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    ∑ i, (𝔼 w, ‖avg (d i) (residual r f) w‖ ^ 2) ≤ 1 := by
  refine (localized d r h f).trans (expect_le univ_nonempty fun w _ => ?_)
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hf w) 2

end Lumen.Energy
