import MaskedMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Taylor
open Real (exp)
open Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open Lumen.Tuple (av)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]
variable {t B D M : ℝ}

/-- Freeze the prefactor, then absorb (|t|+t²)/p. -/
theorem absorb {A E S L P C G p b : ℝ} (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hp : 0 < p) (hb : 0 < b)
    (hd : 0 ≤ D) (ht : |t| + t^2 ≤ p)
    (h : |A - E*(t*S)| ≤ E*(remainder n t (P/p)*L))
    (hl : L ≤ C/b) (hs : |S| ≤ G*(D+1/p)/b) :
    |A| ≤ E * ((G + (4*(n:ℝ)+1)*P*C) * (1 + |t| * D) / b) := by
  let H := (4*(n:ℝ)+1)*P*C
  have ht₁ : |t| / p ≤ 1 := (div_le_one hp).mpr (by linarith [sq_nonneg t])
  have ht₂ : t^2 / p ≤ 1 + |t| * D :=
    (div_le_one hp).mpr (by linarith [abs_nonneg t]) |>.trans (le_add_of_nonneg_right (by positivity))
  have hnum : G * (|t| / p + |t| * D) + H * (t^2 / p) ≤ (G+H)*(1 + |t| * D) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left ht₁ _) hG)
      (mul_le_mul_of_nonneg_left ht₂ (by unfold H; positivity))
  calc
    _ = |E*(t*S) + (A - E*(t*S))| := by ring_nf
    _ ≤ |E*(t*S)| + |A - E*(t*S)| := abs_add_le ..
    _ ≤ E * (|t| * (G*(D+1/p)/b)) + E*(remainder n t (P/p)*(C/b)) := by
      rw [abs_mul, abs_of_nonneg hE, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hE)
        (h.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl (by unfold remainder; positivity)) hE))
    _ = E * ((G * (|t| / p + |t| * D) + H * (t^2 / p)) / b) := by
      unfold remainder H
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hb.le) hE

def stepSize (a : ℕ) (M : ℝ) := 2*a*(M+1)

def coeff (n : ℕ) (M : ℝ) :=
  Absolute.constant n n + (4*(n:ℝ)+1)*stepSize n M*Absolute.coarse n n

theorem coarse_mono {a : ℕ} (ha : a ≤ n) : Absolute.coarse n a ≤ Absolute.coarse n n := by
  unfold Absolute.coarse
  gcongr

theorem constant_mono {a : ℕ} (ha : a ≤ n) :
    Absolute.constant n a ≤ Absolute.constant n n :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (coarse_mono ha) (by norm_num))

theorem coeff_le {a : ℕ} (ha : a ≤ n) (hm : 0 ≤ M) :
    Absolute.constant n a + (4*(n:ℝ)+1)*stepSize a M*Absolute.coarse n a ≤ coeff n M := by
  apply add_le_add (constant_mono ha)
  unfold stepSize Absolute.coarse
  gcongr

end Lumen.Taylor
end
