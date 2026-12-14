import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact identities used in the inverse tests, and separation of the
joint frequencies in the quadratic estimate. -/

namespace Lumen.Address

/-- A phase F/m, including negative F. -/
noncomputable def label (m : ℤ) (F : ℝ) : ℤ :=
  ⌊((m : ℝ)+1) * Int.fract (F/m)⌋

theorem carry (m : ℤ) (hm : m ≠ 0) (F : ℝ) :
    label m F = ⌊F + Int.fract (F/m)⌋ - m * ⌊F/m⌋ := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h : ((m : ℝ)+1) * Int.fract (F/m) =
      (F + Int.fract (F/m)) + ((-(m * ⌊F/m⌋) : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    field_simp
    ring
  rw [label, h, Int.floor_add_intCast, sub_eq_add_neg]

/-- The address circle differs from the unrounded phase by a bounded
correction scaled by t/m. -/
theorem correction (m t : ℤ) (hm : m ≠ 0) (F : ℝ) :
    Int.fract (t * (label m F : ℝ) / m) =
      Int.fract (t * F / m + (t : ℝ) / m *
        (Int.fract (F/m) - Int.fract (F + Int.fract (F/m)))) := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  apply Int.fract_eq_fract.mpr
  refine ⟨-(t * ⌊F/m⌋), ?_⟩
  rw [carry m hm]
  push_cast
  unfold Int.fract
  field_simp
  ring

/-- Invert a progression N_i = B + g*s*i mod g*M, once the lift has
been undone and N-B = g*k. -/
theorem inverse {g M s t B k i : ℤ} (hg : g ≠ 0)
    (ht : t*s ≡ 1 [ZMOD M]) :
    B + g*s*i ≡ B + g*k [ZMOD g*M] ↔ i ≡ t*k [ZMOD M] := by
  have he : B + g*s*i ≡ B + g*k [ZMOD g*M] ↔ s*i ≡ k [ZMOD M] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show B + g*k - (B + g*s*i) = g*(k-s*i) by ring]
    exact ⟨Int.dvd_of_mul_dvd_mul_left hg, fun h => mul_dvd_mul_left _ h⟩
  rw [he]
  constructor
  · intro h
    have H := ((ht.mul_right i).symm)
    rw [one_mul, mul_assoc] at H
    exact H.trans (h.mul_left _)
  · intro h
    have H := ht.mul_right k
    rw [one_mul, mul_comm t s, mul_assoc] at H
    exact (h.mul_left _).trans H

/-- In the rational case j*t = h + L*m, the address modulo one depends
on d/m and the residue class of d modulo j. -/
theorem rationalAddress {j t h L m d r : ℤ}
    (hm : m ≠ 0) (hj : j ≠ 0) (ht : j*t = h + L*m) (hd : r ≡ d [ZMOD j]) :
    Int.fract ((t : ℝ)*d/m) =
      Int.fract (((h : ℝ)*(d/m : ℝ) + L*r) / j) := by
  obtain ⟨v, hv⟩ := hd.dvd
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have ht' : (j : ℝ)*t = h + L*(m : ℝ) := by exact_mod_cast ht
  have hv' : (d : ℝ) - r = j*(v : ℝ) := by exact_mod_cast hv
  apply Int.fract_eq_fract.mpr
  refine ⟨L*v, ?_⟩
  push_cast
  field_simp
  linear_combination (d : ℝ) * ht' + (L : ℝ) * m * hv'

open Filter

/-- No bounded integer relation a + b*t = 0 mod m survives. -/
def Free (m t : ℕ → ℤ) : Prop :=
  ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∀ᶠ n in atTop, ¬ m n ∣ a + b*t n

/-- The constant K absorbs the square of a fixed progression stride
and any fixed nonzero difference of two shifts. A fortiori there is
no divisibility by R*m. -/
theorem separated {m t X : ℕ → ℤ} {g R K h j : ℤ}
    (ht : Free m t) (hg : g ≠ 0) (hR : R ≠ 0) (hK : K ≠ 0)
    (hX : ∀ n, (↑((X n).gcd (m n)) : ℤ) = g) (hp : h ≠ 0 ∨ j ≠ 0) :
    ∀ᶠ n in atTop, ¬ m n ∣ K*(h + j*R*t n)*X n := by
  have hh : K*g*h ≠ 0 ∨ K*g*(j*R) ≠ 0 :=
    hp.imp (mul_ne_zero (mul_ne_zero hK hg))
      (fun hj => mul_ne_zero (mul_ne_zero hK hg) (mul_ne_zero hj hR))
  filter_upwards [ht _ _ hh] with n hn
  intro hd
  apply hn
  rw [show K*g*h + K*g*(j*R)*t n = K*(h+j*R*t n)*g by ring,
    ← hX n, Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
  exact Int.dvd_add (dvd_mul_of_dvd_left hd _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

#print axioms carry
#print axioms correction
#print axioms inverse
#print axioms rationalAddress
#print axioms separated
end Lumen.Address
