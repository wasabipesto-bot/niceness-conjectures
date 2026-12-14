import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The two mixed coefficients in the continuity argument. All congruences
hold along the chosen subsequence. The hypotheses h₁ and h₇ in
`cubicClosure` are where the *written* quadratic distribution / collision
argument is used. No analytic fact is assumed by the arithmetic lemmas.
-/

namespace Lumen.Offsets

theorem cubeGcd (x m : ℤ) :
    (↑((x^3).gcd m) : ℤ) ∣ (↑((x^2).gcd m) : ℤ)^2 := by
  rw [Int.gcd_eq_gcd_ab (x^2) m]
  generalize (x^2).gcdA m = r
  generalize (x^2).gcdB m = s
  rw [show (x^2 * r + m * s)^2 =
    x^3 * (x * r^2) + m * (2 * x^2 * r * s + m * s^2) by ring]
  exact Int.dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

def mixed (a c : ℤ) := 3*a*c^2 - 2*c^3

theorem mixedDivisor {q a c m U V : ℤ}
    (ha : q*a^3 ≡ U [ZMOD m]) (hc : q*c^3 ≡ V [ZMOD m]) :
    (↑((mixed a c).gcd m) : ℤ) ∣ V^2 * (27*U - 8*V) := by
  have h := (hc.pow 2).mul ((ha.mul_left 27).sub (hc.mul_left 8))
  apply (h.of_dvd (Int.gcd_dvd_right (mixed a c) m)).dvd_iff.mp
  rw [show (q*c^3)^2 * (27*(q*a^3) - 8*(q*c^3)) =
      mixed a c * (q^3 * c^4 * (9*a^2 + 6*a*c + 4*c^2)) by
        unfold mixed
        ring]
  exact dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _

theorem transfer {q r a c m V K : ℤ}
    (hc : q*c^3 ≡ V [ZMOD m]) (hk : r*mixed a c ≡ K [ZMOD m]) :
    (3*q*r)*(a*c^2) ≡ q*K + 2*r*V [ZMOD m] ∧
    ((3*q*r)^2*V)*(a^2*c) ≡ q*(q*K + 2*r*V)^2 [ZMOD m] := by
  have h : (3*q*r)*(a*c^2) ≡ q*K + 2*r*V [ZMOD m] := by
    rw [show 3*q*r*(a*c^2) = q*(r*mixed a c) + 2*r*(q*c^3) by
      unfold mixed
      ring]
    exact (hk.mul_left q).add (hc.mul_left (2*r))
  refine ⟨h, ?_⟩
  apply ((hc.symm.mul_left ((3*q*r)^2)).mul_right (a^2*c)).trans
  rw [show (3*q*r)^2*(q*c^3)*(a^2*c) = q*((3*q*r)*(a*c^2))^2 by ring]
  exact (h.pow 2).mul_left q

abbrev SeqZ := ℕ → ℤ

def Fixed (m X : SeqZ) : Prop :=
  ∃ q T : ℤ, q ≠ 0 ∧ ∀ i, q * X i ≡ T [ZMOD m i]

def SmallGcd (m X : SeqZ) : Prop :=
  ∃ D : ℕ, ∀ i, (X i).gcd (m i) ≤ D

variable {m X Y a c : SeqZ}

theorem fixedOrSplit (h : Fixed m X) :
    SmallGcd m X ∨ ∃ q : ℤ, q ≠ 0 ∧ ∀ i, m i ∣ q * X i := by
  obtain ⟨q, T, hq, hT⟩ := h
  by_cases ht : T = 0
  · subst T
    exact .inr ⟨q, hq, fun i => Int.modEq_zero_iff_dvd.mp (hT i)⟩
  left
  refine ⟨T.natAbs, fun i => ?_⟩
  have hd := ((hT i).of_dvd (Int.gcd_dvd_right (X i) (m i))).dvd_iff.mp
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
  simpa using Int.natAbs_le_of_dvd_ne_zero hd ht

theorem Fixed.add (hx : Fixed m X) (hy : Fixed m Y) :
    Fixed m (fun i => X i + Y i) := by
  obtain ⟨q, U, hq, hu⟩ := hx
  obtain ⟨r, V, hr, hv⟩ := hy
  refine ⟨q*r, r*U + q*V, mul_ne_zero hq hr, fun i => ?_⟩
  rw [show q*r*(X i + Y i) = r*(q*X i) + q*(r*Y i) by ring]
  exact ((hu i).mul_left r).add ((hv i).mul_left q)

theorem Fixed.scale (hx : Fixed m X) (s : ℤ) :
    Fixed m (fun i => s * X i) := by
  obtain ⟨q, U, hq, hu⟩ := hx
  refine ⟨q, s*U, hq, fun i => ?_⟩
  rw [show q*(s*X i) = s*(q*X i) by ring]
  exact (hu i).mul_left s

theorem oneSide {q U V : ℤ} (hq : q ≠ 0) (hv : V ≠ 0)
    (ha : ∀ i, q*(a i)^3 ≡ U [ZMOD m i]) (hc : ∀ i, q*(c i)^3 ≡ V [ZMOD m i])
    (hn : 27*U - 8*V ≠ 0)
    (h : SmallGcd m (fun i => mixed (a i) (c i)) →
         Fixed m (fun i => mixed (a i) (c i))) :
    Fixed m (fun i => a i*(c i)^2) ∧ Fixed m (fun i => (a i)^2*c i) := by
  have hd : SmallGcd m (fun i => mixed (a i) (c i)) := by
    refine ⟨(V^2 * (27*U - 8*V)).natAbs, fun i => ?_⟩
    simpa using Int.natAbs_le_of_dvd_ne_zero (mixedDivisor (ha i) (hc i))
      (mul_ne_zero (pow_ne_zero 2 hv) hn)
  obtain ⟨r, K, hr, hk⟩ := h hd
  have hp : 3*q*r ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hq) hr
  exact ⟨⟨3*q*r, q*K+2*r*V, hp, fun i => (transfer (hc i) (hk i)).1⟩,
         ⟨(3*q*r)^2*V, q*(q*K+2*r*V)^2, mul_ne_zero (pow_ne_zero 2 hp) hv,
          fun i => (transfer (hc i) (hk i)).2⟩⟩

/-- Once the two end offsets are fixed and nonzero, the same bounded-gcd
test on just two interior pieces controls *every* cumulative coefficient. -/
theorem cubicClosure {q U V : ℤ} (hq : q ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0)
    (ha : ∀ i, q*(a i)^3 ≡ U [ZMOD m i]) (hc : ∀ i, q*(c i)^3 ≡ V [ZMOD m i])
    (h₁ : SmallGcd m (fun i => mixed (a i) (c i)) →
          Fixed m (fun i => mixed (a i) (c i)))
    (h₇ : SmallGcd m (fun i => mixed (c i) (a i)) →
          Fixed m (fun i => mixed (c i) (a i)))
    (A B C D : ℤ) :
    Fixed m (fun i => A*(a i)^3 + B*((a i)^2*c i) + C*(a i*(c i)^2) + D*(c i)^3) := by
  have pair : Fixed m (fun i => a i*(c i)^2) ∧ Fixed m (fun i => (a i)^2*c i) := by
    by_cases hn : 27*U - 8*V = 0
    · have hn' : 27*V - 8*U ≠ 0 := by
        intro he
        exact hu (by linarith)
      obtain ⟨h, k⟩ := oneSide hq hu hc ha hn' h₇
      constructor
      · simpa only [mul_comm] using k
      · simpa only [mul_comm] using h
    · exact oneSide hq hv ha hc hn h₁
  have fa : Fixed m (fun i => (a i)^3) := ⟨q, U, hq, ha⟩
  have fc : Fixed m (fun i => (c i)^3) := ⟨q, V, hq, hc⟩
  exact (((fa.scale A).add (pair.2.scale B)).add (pair.1.scale C)).add (fc.scale D)

#print axioms cubeGcd
#print axioms fixedOrSplit
#print axioms cubicClosure
end Lumen.Offsets
