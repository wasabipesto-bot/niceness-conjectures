import Gap
import Denominator

/- Contributor: Lumen, model GPT-6. A divisor test for the (4,2,16) class. -/
namespace Lumen.CubePair
open Lumen.Projection Lumen.Fejer F12S WeylTop

theorem cheap {m t : ℕ} (ht : 7 ≤ t) (hbig : 1000000*t^2 ≤ m) (e j : ℤ) (hj : j = 1 ∨ j = 2)
    (he : e = 1 ∨ e = -1) :
    rho (T m t) (red m (j*8*e*(t : ℤ)^2)) < 1/8 := by
  have hm : 0 < m := by nlinarith
  let r := red m (j*8*e*(t : ℤ)^2)
  have hp : 0 < r := (reduce hm _).1
  have hq : r ≤ m := (reduce hm _).2.1
  have hd : (m : ℤ) ∣ (r : ℤ)*(j*8*e*(t : ℤ)^2) := (red_dvd hm _ _).mpr dvd_rfl
  have hdm : (m : ℤ) ∣ (r : ℤ)*(16*(t : ℤ)^2) := by
    have hv : (m : ℤ) ∣ (r : ℤ)*(j*8*(t : ℤ)^2) := by
      rcases he with rfl|rfl <;> simpa using hd
    rcases hj with rfl|rfl
    · convert dvd_mul_of_dvd_right hv 2 using 1
      ring
    · convert hv using 1
      ring
  have hr : m ≤ r*(16*t^2) := by
    apply Nat.le_of_dvd (by positivity)
    exact_mod_cast hdm
  have hrr : 62500 ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 16*t^2)
    linarith
  have hT : 0 < T m t := Nat.div_pos (by nlinarith) (by omega)
  have hT' := Nat.lt_div_mul_add (a := m) (show 0 < 100*t by omega)
  change m < T m t * (100*t) + 100*t at hT'
  have hm' : (1000000 : ℝ)*(t : ℝ)^2 ≤ m := by exact_mod_cast hbig
  have ht' : (7 : ℝ) ≤ t := by exact_mod_cast ht
  have hT'' : (m : ℝ) < (T m t : ℝ)*(100*t) + 100*t := by exact_mod_cast hT'
  have hs := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
  have hu : 1000*(t : ℝ) ≤ Real.sqrt m := by
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hv : 9*Real.sqrt m ≤ T m t := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 100*t by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) t)]
  have hl : 100 ≤ Real.sqrt r := by
    have hh : (62500 : ℝ) ≤ r := by exact_mod_cast hrr
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r), Real.sqrt_nonneg (r : ℝ)]
  have hsmall := Real.sqrt_le_sqrt (show (r : ℝ) ≤ m by exact_mod_cast hq)
  have h₁ : Real.sqrt r / T m t ≤ 1/9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h₂ : 1 / Real.sqrt r ≤ 1/100 := by gcongr
  apply lt_of_le_of_lt (rho_le _ r hT hp)
  linarith

theorem cancel {m x t : ℕ} (ht : 7 ≤ t) (hbig : 1000000*t^2 ≤ m) (e A p j : ℤ) (hj : j = 1 ∨ j = 2)
    (he : e = 1 ∨ e = -1) (hr : (x : ℤ)^3 = 2*(m : ℤ)*A+8*e) :
    ‖tent (T m t) (T m t)
      (fun n => ee (j * (U m x (p+t*n) - (1/2 + (e : ℝ)*5/24))))‖ < 1/8 := by
  have hm : 0 < m := by nlinarith
  have ht' : 0 < T m t := Nat.div_pos (by nlinarith) (by omega)
  let θ := ((m : ℝ)+1)*(x : ℝ)^3*(t : ℝ)^2 / m
  let β := ((m : ℝ)+1)*(x : ℝ)^3*t*((p : ℝ)+(t-1:ℝ)/2+1/m)/m
  let γ := U m x p - (1/2 + (e : ℝ)*5/24)
  have hpoly (n : ℤ) : U m x (p+t*n) - (1/2 + (e : ℝ)*5/24) = phase θ β γ n := by
    unfold θ β γ U Lumen.Address.phase phase
    push_cast
    ring
  have hh (n : ℤ) : (j : ℝ)*phase θ β γ n =
      phase (j*θ) (j*β) (j*γ) n := by unfold phase; ring
  simp_rw [hpoly,hh]
  let a := j*8*e*(t : ℤ)^2
  obtain ⟨y,hy,hy'⟩ := reduced_phase hm a
  apply lt_of_le_of_lt _ (cheap ht hbig e j hj he)
  apply lemmaC _ _ (reduce hm a).1 ht' y hy
  refine ⟨j*(2*((m : ℤ)+1)*A+8*e)*(t : ℤ)^2, ?_⟩
  rw [← hy']
  have hr' : (x : ℝ)^3 = 2*(m : ℝ)*A+8*e := by exact_mod_cast hr
  unfold θ a
  push_cast
  rw [hr']
  field_simp
  ring

theorem no_long {m x t : ℕ} (hm : 16000000 ≤ m) (ht : 7 ≤ t) (ho : Odd t)
    (hbig : 1000000*t^2 ≤ m) (hd : 2*t ∣ m) (e A : ℤ)
    (he : e = 1 ∨ e = -1) (hr : (x : ℤ)^3 = 2*(m : ℤ)*A+8*e)
    (h₁ : 1 ≤ x) (hx : x < m) : ¬ Long (m+1) x := by
  obtain ⟨g,hg⟩ := hd
  intro h
  obtain ⟨p,hp⟩ := force hm ht ho hbig e A g he (by exact_mod_cast hg.symm) hr h₁ hx h
  have h₁' := cancel ht hbig e A p 1 (Or.inl rfl) he hr
  have h₂' := cancel ht hbig e A p 2 (Or.inr rfl) he hr
  simp only [Int.cast_one, one_mul] at h₁'
  simp only [Int.cast_ofNat] at h₂'
  let f := fun n : ℤ => U m x (p+t*n) - (1/2 + (e : ℝ)*5/24)
  have hlin : tent (T m t) (T m t) (fun n => detect (f n)) =
      (2/3 : ℂ)*tent (T m t) (T m t) (fun n => ee (f n)) -
      (1/2 : ℂ)*tent (T m t) (T m t) (fun n => ee (2*f n)) := by
    unfold tent detect
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change 1/6 ≤ ‖tent (T m t) (T m t) (fun n => detect (f n))‖ at hp
  rw [hlin] at hp
  have hu := hp.trans (norm_sub_le _ _)
  rw [norm_mul, norm_mul, norm_div, norm_div] at hu
  norm_num at hu
  unfold f at hu
  linarith

#print axioms no_long
end Lumen.CubePair
