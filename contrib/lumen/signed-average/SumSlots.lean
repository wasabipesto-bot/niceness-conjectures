import RootAverage
import IndexedFamily

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Average
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Real (exp)
open scoped BigOperators Classical

variable {p R i j k n m s r c c' c₀ a₀ : ℕ} [NeZero p] [NeZero R]
variable {t M K : ℝ}

open Lumen.Indexed (discrepancy)

theorem discrepancy_eq (Z : Tests p R n s) {d e : Path p R} (h : agree d e (2*j)) :
    discrepancy Z j d = discrepancy Z j e := by
  have he : (fun a : Slot p R n s => Family.sign (dev (Z a.2) j d) a.1) =
      fun a => Family.sign (dev (Z a.2) j e) a.1 := by
    funext a
    rw [dev_eq (Z a.2) h]
  unfold discrepancy
  rw [he]

def integrand (Z : Tests p R n s) (j : ℕ) (t : ℝ) (d : Path p R) :=
  (1 + |t| * discrepancy Z j d) * potential Z j t d

/-- The upper bound at one slot and one root of the original longer split. -/
def PerSlot (Z : Tests p R n s) (i m c : ℕ) (t K : ℝ) : Prop :=
  let r := i+1-m
  let k := m-(n+1)
  ∀ (y : ℕ) (a : Slot p R n s),
    let d := rootPath p R r m c y
    contribution (Z a.2) r m k n c y (Family.sign t a.1) ≤
      mass d (2*r+2*k) * (exp (Family.sign t a.1 * dev (Z a.2) (r+k) d) *
        (K * (1 + |t| * discrepancy Z (r+k) d) / ((p:ℝ)*R)))

theorem sum_root (Z : Tests p R n s) (hc : p.Coprime R) (hm : n+1 ≤ m) (hu : m ≤ i+1)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv : R^(i-n)*c₀ ≡ 1 [MOD p^(i-n)])
    (hs : PerSlot Z i m c t K) (y : ℕ) :
    let d := rootPath p R (i-n) 0 c₀ y
    (∑ a : Slot p R n s, contribution (Z a.2) (i+1-m) m (m-(n+1)) n c y
      (Family.sign t a.1)) ≤ K / ((p:ℝ)*R) * (mass d (2*(i-n)) * integrand Z (i-n) t d) := by
  intro d
  let e := rootPath p R (i+1-m) m c y
  have hj : i+1-m+(m-(n+1)) = i-n := by omega
  have h : agree e d (2*(i-n)) :=
    lower_agree hc hj (Nat.sub_le _ _) (by rwa [Nat.sub_add_cancel hu]) hv y
  have H := sum_le_sum (s := univ) fun a _ => hs y a
  refine H.trans_eq ?_
  simp only [← sum_mul, ← mul_sum, ← Nat.mul_add, hj]
  change mass e (2*(i-n)) * (potential Z (i-n) t e *
    (K * (1 + |t| * discrepancy Z (i-n) e) / ((p:ℝ)*R))) = _
  rw [mass_eq h,potential_eq Z h,discrepancy_eq Z h,integrand]
  ring

theorem sum_changes (Z : Tests p R n s) (hc : p.Coprime R) (hm : n+1 ≤ m) (hu : m ≤ i+1)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv : R^(i-n)*c₀ ≡ 1 [MOD p^(i-n)])
    (hs : PerSlot Z i m c t K) (a₀ : ℕ) :
    changes i m c a₀ t Z ≤ K / ((p:ℝ)*R) * nu p R (i-n) c₀ a₀ (integrand Z (i-n) t) := by
  unfold changes nu
  rw [← expect_sum_comm, mul_expect]
  exact expect_le_expect fun a _ => sum_root Z hc hm hu hi hv hs (a₀+p*a.val)

end Lumen.Average
end
