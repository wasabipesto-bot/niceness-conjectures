import Guard
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic

/- Contributor: Lumen, model GPT-6
   Issue 201. Clearing with a reduced representative, including negative r. -/
namespace Lumen.LinearGuard

theorem remaining {b a H q : ℕ} (hb : b ≠ 0) (hq : 0 < q) (hqH : q ≤ H)
    (cap : ∀ p : ℕ, p.Prime → p ∣ b → H ≤ (p ^ b.factorization p)^a) :
    b.Coprime (q / q.gcd (b^a)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpb hpd
  have hpow : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p
  have hv : q.factorization p ≤ (b^a).factorization p := by
    have hn := (Nat.le_of_dvd hq hpow).trans (hqH.trans (cap p hp hpb))
    rw [← pow_mul, Nat.mul_comm] at hn
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hn
  have hd : 0 < q / q.gcd (b^a) :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
  have hf := hp.factorization_pos_of_dvd hd.ne' hpd
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hq.ne' (pow_ne_zero a hb), Finsupp.tsub_apply,
      Finsupp.inf_apply, inf_eq_left.mpr hv, tsub_self] at hf
  exact Nat.lt_irrefl _ hf

/-- Take the residue and remove its common divisor with the denominator. -/
theorem reduce {b d : ℕ} (hd : 0 < d) (hc : b.Coprime d) (y : ℤ) :
    ∃ j t : ℕ, ∃ z : ℤ, j < t ∧ t ≤ d ∧ j.Coprime t ∧ b.Coprime t ∧
      y * t = (j + z*t) * d := by
  let u := (y % (d : ℤ)).toNat
  let z := y / (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hu : (u : ℤ) = y % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hu' : u < d := by
    have h : (u : ℤ) < d := hu ▸ Int.emod_lt_of_pos y hd'
    exact_mod_cast h
  let g := u.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right u hd
  have gd : g ∣ d := Nat.gcd_dvd_right _ _
  have gu : g ∣ u := Nat.gcd_dvd_left _ _
  refine ⟨u/g, d/g, z, Nat.div_lt_div_of_lt_of_dvd gd hu', Nat.div_le_self _ _,
    Nat.coprime_div_gcd_div_gcd hg, hc.of_dvd_right (Nat.div_dvd_of_dvd gd), ?_⟩
  have h1 : (↑(u/g) : ℤ) * g = u := by exact_mod_cast Nat.div_mul_cancel gu
  have h2 : (↑(d/g) : ℤ) * g = d := by exact_mod_cast Nat.div_mul_cancel gd
  have hy : y = (u : ℤ) + d*z := by rw [hu]; exact (Int.emod_add_mul_ediv y d).symm
  apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by positivity)
  linear_combination (↑(d/g) * (g : ℤ)) * hy - (d : ℤ) * h1 + (u : ℤ) * h2

def Cleared (b a H : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ H → ∀ r : ℤ,
    ∃ j t : ℕ, ∃ z : ℤ, j < t ∧ t ≤ H ∧ j.Coprime t ∧ b.Coprime t ∧
      r * (b : ℤ)^a * t = (j + z*t) * q

theorem clear {b a H : ℕ} (hb : b ≠ 0)
    (cap : ∀ p : ℕ, p.Prime → p ∣ b → H ≤ (p ^ b.factorization p)^a) :
    Cleared b a H := by
  intro q hq hqH r
  let f := q.gcd (b^a)
  let d := q/f
  have hf : 0 < f := Nat.gcd_pos_of_pos_left _ hq
  have fq : f ∣ q := Nat.gcd_dvd_left _ _
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hq fq) hf
  obtain ⟨k, hk⟩ := (show f ∣ b^a from Nat.gcd_dvd_right _ _)
  obtain ⟨j,t,z,hjt,htd,hc,hb',he⟩ := reduce hd (remaining hb hq hqH cap) (r*k)
  refine ⟨j,t,z,hjt,htd.trans ((Nat.div_le_self _ _).trans hqH),hc,hb',?_⟩
  have h1 : (b : ℤ)^a = f * (k : ℤ) := by exact_mod_cast hk
  have h2 : (q : ℤ) = (d : ℤ)*f := by exact_mod_cast (Nat.div_mul_cancel fq).symm
  rw [h1,h2]
  linear_combination (f : ℤ) * he

/-- The real equality for the coprime spectrum. -/
theorem spectrum {b a H q : ℕ} (h : Cleared b a H) (hq : 0 < q) (hqH : q ≤ H)
    (r : ℤ) : ∃ j t : ℕ, ∃ z : ℤ, j < t ∧ t ≤ H ∧ j.Coprime t ∧ b.Coprime t ∧
      (r : ℝ)*b^a/q = (j : ℝ)/t + z := by
  obtain ⟨j,t,z,hjt,htH,hc,hb,e⟩ := h q hq hqH r
  refine ⟨j,t,z,hjt,htH,hc,hb,?_⟩
  have ht : (0 : ℝ) < t := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le j) hjt
  rw [div_add' _ _ _ ht.ne', div_eq_div_iff (by positivity) ht.ne']
  exact_mod_cast e

theorem allCuts {η C : ℝ} {b w : ℕ} (hC : 0 ≤ C) (he : 0 < η) (he' : η ≤ 1/20)
    (hb : b ≠ 0) (hs : 20 ≤ η*b) (hw : w < guard η b / 2 + 1)
    (hu : height C b ^ 40 ≤ b^(guard η b - w))
    (size : ∀ p : ℕ, p.Prime → p ∣ b →
      b ≤ (p^b.factorization p)^40 ∨ Real.exp (4*C/η) ≤ (↑(p^b.factorization p : ℕ) : ℝ)) :
    Cleared b (guard η b - w) (height C b) := by
  apply clear hb
  intro p hp hpb
  rcases size p hp hpb with h|h
  · exact fortieth hu h
  · exact constant hC he he' hs hw h

end Lumen.LinearGuard
