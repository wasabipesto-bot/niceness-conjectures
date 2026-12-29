import SignedStep

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Average
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Real (exp)
open scoped BigOperators Classical

variable {p R i j k n m s r c c' c₀ a₀ : ℕ} [NeZero p] [NeZero R]
variable {t M K : ℝ}

/-- Original root average with no high words. At depths zero and one the
root set has cardinality one. No renormalization by the surviving mass. -/
def nu (p R : ℕ) [NeZero p] [NeZero R] (j c a₀ : ℕ) (f : Path p R → ℝ) :=
  𝔼 a : Fin (p^(j-1)),
    let d := rootPath p R j 0 c (a₀+p*a.val)
    mass d (2*j) * f d

def potential (Z : Tests p R n s) (j : ℕ) (t : ℝ) (d : Path p R) :=
  ∑ a : Slot p R n s, exp (Family.sign t a.1 * dev (Z a.2) j d)

theorem potential_eq (Z : Tests p R n s) {d e : Path p R} (h : agree d e (2*j)) :
    potential Z j t d = potential Z j t e :=
  sum_congr rfl fun a _ => by rw [dev_eq (Z a.2) h]

theorem lower_agree (hc : p.Coprime R) (hj : r+k = j) (hk : k ≤ m)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (hv : R^j*c₀ ≡ 1 [MOD p^j]) (y : ℕ) :
    agree (rootPath p R r m c y) (rootPath p R j 0 c₀ y) (2*j) := by
  simpa only [hj] using root_agree (r' := j) (m' := 0) (k' := 0) hc hj hk le_rfl hi hv y

theorem observed_slot (z : Test p R) (t : ℝ) (a₀ : ℕ) (hc : p.Coprime R)
    (hm : m ≤ j) (hi : R^j*c ≡ 1 [MOD p^j]) (hv : R^j*c₀ ≡ 1 [MOD p^j]) :
    (observed p R (j-m) m c a₀ (payoff z j t)).re =
      nu p R j c₀ a₀ (fun d => exp (t*dev z j d)) := by
  unfold observed nu
  rw [Complex.re_expect, Nat.sub_add_cancel hm]
  apply expect_congr rfl
  intro a _
  let y := a₀+p*a.val
  let x := Bins.low p R (j-m) m c y
  let w := Energy.words p R (j-m) m c y
  have he : agree (path x w) (rootPath p R j 0 c₀ y) (2*j) :=
    lower_agree hc (Nat.sub_add_cancel hm) le_rfl (by rwa [Nat.sub_add_cancel hm]) hv y
  have hpay : payoff z j t x w = ↑(exp (t*dev z j (path x w))) := by
    simpa only [Nat.sub_add_cancel hm] using payoff_eq z t x w
  have hw := complete x w
  rw [← Nat.mul_add, Nat.sub_add_cancel hm] at hw
  change ((Bins.paired p R ∅ x (Bins.high p R m w) : ℂ) * payoff z j t x w).re = _
  rw [hpay, ← hw, mass_eq he, dev_eq z he, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul,sub_zero]

/-- Exact identification of C4.52's originalSum, including both signs. -/
theorem original (Z : Tests p R n s) (t : ℝ) (a₀ : ℕ) (hc : p.Coprime R)
    (hm : m ≤ j) (hi : R^j*c ≡ 1 [MOD p^j]) (hv : R^j*c₀ ≡ 1 [MOD p^j]) :
    originalSum j m c a₀ t Z = nu p R j c₀ a₀ (potential Z j t) := by
  unfold originalSum
  simp only [observed_slot _ _ a₀ hc hm hi hv, nu, potential, mul_sum, expect_sum_comm]

end Lumen.Average
end
