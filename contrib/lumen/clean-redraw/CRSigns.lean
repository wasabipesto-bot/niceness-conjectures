import CRMean
import Letters

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Redraw
open Real Finset Lumen.PolyTest Lumen.ProductTest Lumen.Saving Lumen.DigitCenter
open Lumen.Sampled Lumen.Parent Lumen.ShellEnergy
open scoped BigOperators Classical
variable {b i d n l m : ℕ} {N c γ R ξ : ℝ} {X Y : Type}
variable {D : Type} [Fintype D] [DecidableEq D]
open Lumen.Bins

def clean (F : Finset D) (x : Fin n → D) (y : Fin l → D) : ℝ :=
  if ok F x ∧ ok F y ∧ apart x y then 1 else 0

theorem separate (F : Finset D) :
    Sep (fun (x : Fin n → D) (y : Fin l → D) => clean F x y / 2^(n+l)) := by
  have h := (allowed (n:=n) (m:=l) F).mul signs
  convert h using 1
  funext x y
  by_cases hx : ok F x <;> by_cases hy : ok F y <;> by_cases hxy : apart x y <;>
    simp [clean,hx,hy,hxy]

theorem transfer (F : Finset D) (T : ((Fin n → D) → (Fin l → D) → ℝ) →ₗ[ℝ] ℂ)
    {ε : ℝ} (ht : ∀ (g : (Fin n → D) → ℝ) (f : (Fin l → D) → ℝ), (∀ x, |g x| ≤ 1) → (∀ y, |f y| ≤ 1) →
      ‖T (fun x y => g x*f y)‖ ≤ ε) :
    ‖T (clean F)‖ ≤ 2^(n+l)*ε := by
  let K := fun (x : Fin n → D) (y : Fin l → D) => clean F x y / 2^(n+l)
  have h : Sep K := separate F
  have hK : (clean F : (Fin n → D) → (Fin l → D) → ℝ) = ((2:ℝ)^(n+l)) • K := by
    funext x y
    simp only [K,Pi.smul_apply,smul_eq_mul]
    field_simp
  have hh : ‖T K‖^1 ≤ ε := h.transfer T (by simpa only [pow_one] using ht)
  rw [hK,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [pow_one] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Lumen.Redraw
end
