-- Contributor: Lumen, model GPT-6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.ThreeDyadic

-- Rounding argument adapted from ../cofactor-four/Four.lean.
-- Keep the wrap period b and the phase scale M separate.
def raw (m X k : ℤ) : ℤ :=
  (m+1)*X*(m^2*k*(k-1)+2*m*k+2)

def label (b M u : ℤ) : ℤ := (u / M) % b

theorem stable {b M u u' d k : ℤ} (hm : 0 < M)
    (eq : u' - u = M*(b*k) + d) (lo : 0 ≤ u % M + d)
    (hi : u % M + d < M) : label b M u = label b M u' := by
  have hu : u' / M = u / M + b*k := by
    apply (Int.ediv_eq_iff_of_pos hm).mpr
    have h := Int.emod_add_mul_ediv u M
    constructor <;> nlinarith
  unfold label
  rw [hu, Int.add_mul_emod_self_left]

theorem pair (m X c q D ζ τ L i : ℤ)
    (hX : q*X = m*ζ + τ) (hw : D*(τ*(2*c-1)+2*ζ) = m*L) :
    raw m X (c+i*q*D) - raw m X (c-i*q*D) =
      (2*m^3)*((m+1)*(ζ*i*D*(2*c-1)+i*L)) + 4*(m+1)*m*i*D*τ := by
  unfold raw
  linear_combination 2*(m+1)*i*D*(m^2*(2*c-1)+2*m)*hX + 2*(m+1)*m^2*i*hw

def Miss (b M u v d : ℤ) : Prop :=
  (∃ k, v-u = M*(b*k)+d) ∧ label b M u ≠ label b M v

theorem outside {b M u v d : ℤ} (hm : 0 < M) (h : Miss b M u v d) :
    0 ≤ u%M ∧ u%M < M ∧ (u%M+d < 0 ∨ M ≤ u%M+d) := by
  obtain ⟨⟨k,hk⟩,hn⟩ := h
  have bad : ¬ (0 ≤ u%M+d ∧ u%M+d < M) := fun p => hn (stable hm hk p.1 p.2)
  exact ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, by omega⟩

theorem small {M z : ℤ} (hm : 0 < M) (hl : -M < M*z) (hr : M*z < M) : z = 0 := by
  rcases le_or_gt z (-1) with h | h
  · have := mul_le_mul_of_nonneg_left h hm.le
    omega
  by_contra hn
  have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hm.le
  omega

/-- Three failed reflections with the same drift cannot have a second
difference of exact order three modulo the scale. -/
theorem triple {b M u u' v v' w w' d N : ℤ} (hm : 0 < M)
    (h₁ : Miss b M u u' d) (h₂ : Miss b M v v' d) (h₃ : Miss b M w w' d)
    (lo : -M < 6*d) (hi : 6*d < M)
    (hz : 3*(u-2*v+w) = M*N) : 3 ∣ N := by
  have a := outside hm h₁
  have c := outside hm h₂
  have e := outside hm h₃
  have key : 3*(u%M-2*(v%M)+w%M) = M*(N-3*(u/M-2*(v/M)+w/M)) := by
    linear_combination hz + 3 * Int.emod_add_mul_ediv u M -
      6 * Int.emod_add_mul_ediv v M + 3 * Int.emod_add_mul_ediv w M
  have short : -M < 3*(u%M-2*(v%M)+w%M) ∧ 3*(u%M-2*(v%M)+w%M) < M := by omega
  rw [key] at short
  have := small hm short.1 short.2
  omega

theorem second (m X k P : ℤ) :
    raw m X k - 2*raw m X (k+P) + raw m X (k+2*P) =
      2*m^2*(m+1)*X*P^2 := by
  unfold raw
  ring

/-- Two failed reflections separated by J = m/24 force a short
residue at 2Z. The multiplier is odd when m and J are even and Z is odd. -/
theorem translate (m Z k J d u' v' : ℤ) (hm : 0 < m) (hJ : 24*J=m)
    (h₁ : Miss (m+1) (2*m^3) (raw m (3*Z) k) u' d)
    (h₂ : Miss (m+1) (2*m^3) (raw m (3*Z) (k+J)) v' d) :
    let M := 2*m^3
    let H := 16*(raw m (3*Z) (k+J)/M-raw m (3*Z) k/M) -
      ((m+1)*Z*(2*k+J-1)+2*Z)
    |2*m^2*(2*Z-m*H)| < 16*|d| := by
  intro M H
  let u := raw m (3*Z) k
  let v := raw m (3*Z) (k+J)
  have hp : 0 < M := by dsimp [M]; positivity
  have a := outside hp h₁
  have b := outside hp h₂
  have h : 16*(v-u) = M*((m+1)*Z*(2*k+J-1)+2*Z)+4*m^2*Z := by
    dsimp [M,v,u,raw]
    linear_combination 2*(m+1)*Z*(m^2*(2*k+J-1)+2*m)*hJ
  have key : 2*m^2*(2*Z-m*H) = 16*(v%M-u%M) := by
    dsimp [H,M,v,u] at *
    linear_combination -h - 16 * Int.emod_add_mul_ediv (raw m (3*Z) (k+J)) (2*m^3) +
      16 * Int.emod_add_mul_ediv (raw m (3*Z) k) (2*m^3)
  rw [key]
  have hd := le_abs_self d
  have hdn := neg_le_abs d
  apply abs_lt.mpr
  dsimp [u,v,M] at *
  omega

#print axioms triple
#print axioms second
#print axioms pair
#print axioms translate
end Lumen.ThreeDyadic
