import OneSlot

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

omit [NeZero p] in
/-- One sufficient range above both temperature schedules. -/
theorem temperature (hp : 8 ≤ (p:ℝ)) (ht : |t| ^ 3 ≤ p)
    (hm : ((n+1:ℝ)*stepSize n M)^2 ≤ p) : Small p n t M := by
  have h : 2*t^2 ≤ p := by
    rw [← sq_abs t]
    rcases le_total |t| 2 with ha|ha
    · nlinarith [abs_nonneg t]
    · nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg |t|)]
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    nlinarith [sq_nonneg ((n+1:ℝ)*stepSize n M - |t|),sq_abs t]
  · nlinarith [sq_nonneg (|t| - 1),sq_abs t]

/-- One slot of the signed sum, using the identical lower digits, words and mass
as Moving.contribution. No inverse hypothesis is needed for this estimate. -/
theorem slot_bound (z : Test p R) (r m k n c y : ℕ) (b : Bool) (hk : k+(n+1) ≤ m)
    (hc : p.Coprime R) (hp : 3*(p/2+2*(n+1)) ≤ 2*p) (hw : R ≤ p^n)
    (hm : Absolute.ChargeBound z M) (ha : z.arity ≤ n)
    (hi : 2*(r+k+n+1) ≤ p*R) (ht : Small p n t M)
    (hf : let d := path (Bins.low p R r m c y) (Energy.words p R r m c y)
          0 < mass d (2*r+2*k) → D < 1/10 → FineInputs z d (r+k) n D) :
    let d := path (Bins.low p R r m c y) (Energy.words p R r m c y)
    |contribution z r m k n c y (Family.sign t b)| ≤
      mass d (2*r+2*k) * (exp (Family.sign t b * dev z (r+k) d) *
        (coeff n M * (1 + |t| * D) / ((p:ℝ)*R))) := by
  have h := weighted (Bins.low p R r m c y) (Energy.words p R r m c y) hk hc hp hw
    z hm ha hi (small_sign (b := b) ht) hf
  have he : |Family.sign t b| = |t| := by cases b <;> simp [Family.sign]
  simp only [he] at h
  exact h

end Lumen.Taylor
end
