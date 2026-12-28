import PrefixLaw
import Lifts

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m k u : ℕ} [NeZero p] [NeZero R]

/-- u holds the first r digits of one of the two representatives. -/
def fits (r u : ℕ) (w : DigitWord p R m) :=
  R^(r+m) ∣ u + (p*R)^r * w.val

omit [NeZero p] [NeZero R] in
theorem reduce {n : ℕ} (v : ℕ) (h : R^(r+n) ∣ u + (p*R)^r * v) :
    R^(r+n) ∣ u + (p*R)^r * (v % (p*R)^n) := by
  have he : (p*R)^r * (v % (p*R)^n) ≡ (p*R)^r * v [MOD (p*R)^(r+n)] := by
    rw [pow_add]
    exact (Nat.mod_modEq _ _).mul_left' _
  exact Nat.modEq_zero_iff_dvd.mp (((he.of_dvd (pow_dvd_pow_of_dvd
    (dvd_mul_left R p) _)).add_left u).trans (Nat.modEq_zero_iff_dvd.mpr h))

omit [NeZero p] [NeZero R] in
theorem start (r m : ℕ) {z : ℕ} (hz : R^(r+m) ∣ z) :
    fits r (z % (p*R)^r) (↑(z / (p*R)^r) : DigitWord p R m) := by
  unfold fits
  rw [ZMod.val_natCast]
  apply reduce
  rwa [Nat.mod_add_div]

theorem advance {w : DigitWord p R m} (hw : fits r u w) (hk : k ≤ m) (a : ℕ) :
    fits r u (shift w k a) := by
  unfold fits
  rw [value]
  apply reduce
  rw [mul_add, ← add_assoc]
  refine dvd_add hw ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_pow, mul_assoc (p^(r+k)), ← pow_add,
    show r+k+(m-k) = r+m by omega]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- The p alternatives are precisely the digits that pass the next
    divisibility test on the already exposed integer. -/
theorem indicated (hc : p.Coprime R) {w : DigitWord p R m} (hw : fits r u w)
    (hk : k < m) (d : Letter p R) :
    d ∈ univ.image (fun a : Fin p => digit (shift w k a.val) k) ↔
      R^(r+k+1) ∣ (u + (p*R)^r * (w.val % (p*R)^k)) + (p*R)^(r+k)*d.val := by
  simp only [full_bin hc w hk, binSet, mem_filter, mem_univ, true_and]
  let v := u + (p*R)^r * (w.val % (p*R)^k)
  let y := w.val / (p*R)^k
  have he : v + (p*R)^(r+k)*y ≡ 0 [MOD R^(r+k+1)] := by
    unfold v y
    rw [pow_add (p*R) r k, mul_assoc, add_assoc u, ← mul_add, Nat.mod_add_div]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow R (by omega : r+k+1 ≤ r+m)) hw)
  have ho : offset p R d = offset p R (digit w k) ↔ d.val ≡ y [MOD R] := by
    rw [Fin.ext_iff]
    change d.val % R = (y % (p*R)) % R ↔ d.val % R = y % R
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  rw [ho, ← Lumen.Offset.offset (w:=v) (n:=r+k) (NeZero.pos R) hc.symm,
    ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩

omit [NeZero p] in
/-- For a nonempty suffix its entire class is determined by this prefix.
    The same statement applies at any shorter end depth by divisibility. -/
theorem suffix (hc : p.Coprime R) {w : DigitWord p R m} (hw : fits r u w)
    (hk : k < m) (z : ℕ) :
    R^(r+m) ∣ (u + (p*R)^r * (w.val % (p*R)^k)) + (p*R)^(r+k)*z ↔
      z ≡ w.val / (p*R)^k [MOD R^(m-k)] := by
  let v := u + (p*R)^r * (w.val % (p*R)^k)
  let y := w.val / (p*R)^k
  have he : v + (p*R)^(r+k)*y ≡ 0 [MOD R^(r+m)] := by
    unfold v y
    rw [pow_add (p*R) r k, mul_assoc, add_assoc u, ← mul_add, Nat.mod_add_div]
    exact Nat.modEq_zero_iff_dvd.mpr hw
  have h := Lumen.Offset.continuation (w:=v) (x:=z) (y:=y) (r:=r+k) (n:=r+m-1)
    (NeZero.pos R) hc.symm (by omega)
  rw [show r+m-1-(r+k)+1 = m-k by omega, show r+m-1+1 = r+m by omega] at h
  rw [← h, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun H => H.trans he.symm, fun H => H.trans he⟩

end Lumen.Law
end
