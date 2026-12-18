-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Lumen.HeavySeven

/-- Cancellation at *every* power of two. -/
theorem cancel (i : ℕ) (y : ℤ) (ho : y%2 = 1) (x : ℤ)
    (h : 2^i ∣ x*y) : 2^i ∣ x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ'] at h ⊢
    have h₂ : 2 ∣ x*y := Int.dvd_trans (dvd_mul_right _ _) h
    have h0 := Int.emod_eq_zero_of_dvd h₂
    rw [Int.mul_emod, ho, mul_one, Int.emod_emod] at h0
    obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero h0
    rw [ht, mul_assoc] at h
    rw [ht]
    exact mul_dvd_mul_left _ (ih t (Int.dvd_of_mul_dvd_mul_left (by decide) h))

theorem cube_cancel (i : ℕ) (a c : ℤ) (ha : a%2 = 1) (hc : c%2 = 1)
    (h : 2^i ∣ a^3-c^3) : 2^i ∣ a-c := by
  rw [show a^3-c^3 = (a-c)*(a^2+a*c+c^2) by ring] at h
  have ma : a ≡ 1 [ZMOD 2] := ha
  have mc : c ≡ 1 [ZMOD 2] := hc
  have hot := ((ma.pow 2).add (ma.mul mc)).add (mc.pow 2)
  exact cancel i _ (hot : (a^2+a*c+c^2)%2 = 1) _ h

theorem combine (i : ℕ) (x : ℤ) (h : 2^i ∣ x) (h7 : 7 ∣ x) :
    7*2^i ∣ x := by
  obtain ⟨t,rfl⟩ := h7
  rw [mul_comm] at h
  exact mul_dvd_mul_left _ (cancel i 7 (by decide) t h)

/-- Both signs retained. The interior coefficient is that of XII8 segment 1. -/
theorem middle (m a c A B e f : ℤ) (i : ℕ) (hm : m = 7*2^i)
    (ha : 0 < a ∧ a < m) (hc : 0 < c ∧ c < m) (hne : a ≠ c)
    (ha7 : 7 ∣ a) (hc7 : 7 ∣ c) (hao : a%2 = 1) (hco : c%2 = 1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hA : a^3 = 7*m*A+49*e) (hB : c^3 = 7*m*B+49*f) :
    a+c = m ∧ f = -e ∧ ∃ J : ℤ, 3*a*c^2-2*c^3 = 7*m*J + 245*e := by
  have hsign : f = -e := by
    by_contra ne
    have hsame : f = e := by omega
    have hd : 2^i ∣ a^3-c^3 := by
      refine ⟨49*(A-B), ?_⟩
      rw [hA,hB,hsame,hm]
      ring
    have ht : m ∣ a-c := hm.symm ▸ combine i _ (cube_cancel i a c hao hco hd)
      (Int.dvd_sub ha7 hc7)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega)
    omega
  have hd : 2^i ∣ a^3-(-c)^3 := by
    refine ⟨49*(A+B), ?_⟩
    rw [show (-c)^3 = -(c^3) by ring, hA,hB,hsign,hm]
    ring
  have hu := cube_cancel i a (-c) hao (by omega) hd
  rw [sub_neg_eq_add] at hu
  have ht : m ∣ a+c := hm.symm ▸ combine i _ hu (Int.dvd_add ha7 hc7)
  have hsum : a+c = m := by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_sub ht (dvd_refl m)) (by omega)
    omega
  refine ⟨hsum,hsign,?_⟩
  obtain ⟨u,hu⟩ := ha7
  obtain ⟨v,hv⟩ : 7 ∣ m := ⟨2^i, hm⟩
  refine ⟨5*A-12*u*a+9*u*m-2*v*m,?_⟩
  rw [show c = m-a by omega]
  linear_combination 5*hA + (-12*a*m+9*m^2)*hu - 2*m^2*hv

/-- Signed starting value a and positive step s, in units 1/m².
    One circuit suffices, and the same lift works throughout the window. -/
theorem circuit (a s D n T : ℤ) (hd : 0 < D) (hs : 0 < s)
    (hn : D ≤ n*s) :
    ∃ j u : ℤ, 0 ≤ j ∧ j < n ∧
      ∀ v : ℤ, -T ≤ v → v ≤ T →
      -(T+1)*s ≤ a+(j+v)*s-D*u ∧ a+(j+v)*s-D*u ≤ (T+1)*s := by
  let r := (-a)%D
  let j := r/s
  have h0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have h1 : r < D := Int.emod_lt_of_pos _ hd
  have h2 : 0 ≤ r%s := Int.emod_nonneg _ hs.ne'
  have h3 : r%s < s := Int.emod_lt_of_pos _ hs
  have h4 : j*s+r%s = r := Int.ediv_mul_add_emod r s
  have h5 : r+D*((-a)/D) = -a := Int.emod_add_mul_ediv _ _
  refine ⟨j,-((-a)/D),?_,?_,?_⟩
  · exact Int.ediv_nonneg h0 hs.le
  · apply Int.lt_of_mul_lt_mul_right _ hs.le
    omega
  · intro v hv hv'
    have hv₁ := Int.mul_le_mul_of_nonneg_right hv hs.le
    have hv₂ := Int.mul_le_mul_of_nonneg_right hv' hs.le
    constructor <;> linarith only [hv₁,hv₂,h2,h3,h4,h5,hs]

#print axioms middle
#print axioms circuit
end Lumen.HeavySeven
