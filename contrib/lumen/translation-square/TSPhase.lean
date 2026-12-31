import PSGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translate
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.KL (wave wave_add unit_wave)
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {β t N ξ c γ : ℝ} {a : ℤ × ℤ → ℂ}

def move (β t : ℝ) (h : ℕ) : ℝ × ℝ := (h*β*(2*t), h*β*(3*t^2))

def meanShift (H : ℕ) (β : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) (z : ℝ × ℝ) :=
  (∑ h ∈ range H, F (z + move β t h)) / (H:ℂ)

def slope (k : ℤ × ℤ) (t : ℝ) : ℝ := k.1*(2*t) + k.2*(3*t^2)

def pulse (H : ℕ) (β t : ℝ) (k : ℤ × ℤ) :=
  Fejer.block H (β*slope k t) / (H:ℂ)

def shifted (H : ℕ) (β t : ℝ) (a : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :=
  a k * pulse H β t k

theorem phase (k : ℤ × ℤ) (z : ℝ × ℝ) (β t : ℝ) (h : ℕ) :
    character k (z + move β t h) = character k z * wave (h*(β*slope k t)) := by
  rw [character,character,← wave_add]
  simp only [Prod.fst_add,Prod.snd_add,move,slope]
  congr 1
  ring

theorem expansion (D H : ℕ) (β t : ℝ) (a : ℤ × ℤ → ℂ) :
    meanShift H β (poly D a) t = poly D (shifted H β t a) := by
  funext z
  unfold meanShift poly
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [phase,shifted,pulse,Fejer.block,div_eq_mul_inv,sum_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun h _ => by ring

theorem mean_bound (hH : 0 < H) {g : ℕ → ℂ} {B : ℝ} (h : ∀ j ∈ range H, ‖g j‖ ≤ B) :
    ‖(∑ j ∈ range H, g j) / (H:ℂ)‖ ≤ B := by
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range,mul_comm]

theorem pulse_bound (hH : 0 < H) (β t : ℝ) (k : ℤ × ℤ) : ‖pulse H β t k‖ ≤ 1 :=
  mean_bound hH (fun _ _ => (unit_wave _).le)

theorem small (hH : 0 < H) {F : ℝ × ℝ → ℂ} (hf : Small F) (β t : ℝ) :
    Small (meanShift H β F t) :=
  fun _ => mean_bound hH fun _ _ => hf _

end Lumen.Translate
end
