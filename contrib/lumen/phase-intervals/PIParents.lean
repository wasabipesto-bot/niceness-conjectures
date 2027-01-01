import PIDiscrepancy
import WPScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}
open Lumen.WeightedParents
variable {q A B η : ℝ} {b n P T u v : ℕ}

structure Grid (q A B : ℝ) (n b : ℕ) (w : ℕ → ℝ) : Prop where
  power : q = 3/2 ∨ q = 2/3
  base : 0 < b
  scale : (b:ℝ) ≤ B
  lo : B/8 ≤ A
  hi : A+n ≤ B
  mask : ∀ r, 0 ≤ w r ∧ w r ≤ 1

def value (q A B : ℝ) (b j r : ℕ) :=
  let m := (b:ℝ)*B
  m*((b*(A+j)+r)/m)^q

def score (q A B : ℝ) (b : ℕ) (w : ℕ → ℝ) (j : ℕ) (k : ℤ) :=
  peak (entry q A B k b (fun r => (w r:ℂ)) j) b

def total (D : ℕ) (q A B : ℝ) (b : ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑ k ∈ modes D, score q A B b w j k

theorem below_peak (q A B : ℝ) (j D : ℕ) (w : ℕ → ℝ) (hu : u ≤ v) (hv : v ≤ b) :
    remainder D (Ico u v) w (value q A B b j) ≤ total D q A B b w j := by
  refine sum_le_sum fun k _ => ?_
  simpa only [fourier,value,score,entry,mul_assoc] using
    below (entry q A B k b (fun r => (w r:ℂ)) j) hu hv

variable (g : Grid q A B n b w)
include g

theorem digit_mass (hu : u ≤ v) (hv : v ≤ b) : ∑ r ∈ Ico u v, w r ≤ (b:ℝ) := by
  refine (sum_le_sum fun r _ => (g.mask r).2).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast (show v-u ≤ b by omega)

theorem one_frequency (hp : 32*D ≤ P) (hb : P^5 ≤ b) {k : ℤ} (hk : k ∈ modes D) :
    (P:ℝ)^2 * ∑ j ∈ range n, (score q A B b w j k)^2 ≤ 64*B*b^2 := by
  have hw : ∀ r, ‖(w r:ℂ)‖ ≤ 1 := by
    intro r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g.mask r).1]
    exact (g.mask r).2
  obtain ⟨hl,hu⟩ := mode_bound hk
  have he : 32*|(k:ℝ)| ≤ P :=
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 32)).trans (by exact_mod_cast hp)
  exact (power_scale g.power hw hl he hb g.scale g.lo g.hi).1

theorem good (hd : 0 < D) (hr : 0 < ρ)
    (hj : total D q A B b w j ≤ η*b) (hu : u ≤ v) (hv : v ≤ b)
    (a : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    |hits (Ico u v) w (value q A B b j) a l - l*(∑ r ∈ Ico u v, w r)| ≤
      (loss D ρ + η)*b := by
  rw [add_mul]
  exact (discrepancy hd hr (fun r _ => (g.mask r).1) _ a hl hl').trans
    (add_le_add (mul_le_mul_of_nonneg_left (digit_mass g hu hv) (by unfold loss; positivity))
      ((below_peak q A B j D w hu hv).trans hj))

end Lumen.PhaseIntervals
end
