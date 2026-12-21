import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.ListWindow

theorem cube (a B y d j C Q : ℤ) (hd : C*Q ∣ (B*d)^2) :
    ((a+d*j)*B+y)^3 ≡ (a*B+y)^3 + 3*(a*B+y)^2*(B*d)*j [ZMOD C*Q] := by
  symm
  apply Int.modEq_iff_dvd.mpr
  convert dvd_mul_of_dvd_left hd (j^2 * (3*(a*B+y)+B*d*j)) using 1
  ring

theorem block {x y C Q : ℤ} (hC : 0 < C) (h : x ≡ y [ZMOD C*Q]) :
    x / C % Q = y / C % Q := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  have hy : y = x + Q*z*C := by linarith
  rw [hy, Int.add_mul_ediv_right _ _ hC.ne', Int.add_mul_emod_self_left]

theorem read (a B y d j t i C Q r : ℤ) (hC : 0 < C) (hd : C*Q ∣ (B*d)^2)
    (hr : 3*(a*B+y)^2*(B*d)*t ≡ r [ZMOD C*Q]) :
    ((a+d*(j+t*i))*B+y)^3 / C % Q =
    ((a*B+y)^3 + 3*(a*B+y)^2*(B*d)*j + r*i) / C % Q := by
  apply block hC
  apply (cube a B y d (j+t*i) C Q hd).trans
  rw [mul_add, ← mul_assoc _ t i, ← add_assoc]
  exact (hr.mul_right i).add_left _

theorem step (c m : ℤ) (T : ℕ) (hm : 0 < m) (ht : 0 < T) :
    ∃ t r : ℤ, 0 < t ∧ t ≤ T ∧ c*t ≡ r [ZMOD m] ∧ -m < T*r ∧ T*r < m := by
  let z (n : ℕ) := c * (n:ℤ) % m
  let f (n : ℕ) := ((T * z n) / m).toNat
  have z0 (n) : 0 ≤ z n := Int.emod_nonneg _ hm.ne'
  have tp : (0:ℤ) < T := by omega
  have nn (n) : 0 ≤ (T * z n) / m := Int.ediv_nonneg
      (mul_nonneg tp.le (z0 n)) hm.le
  have maps : Set.MapsTo f (↑(Finset.range (T+1))) (↑(Finset.range T)) := by
    intro n _
    have h : (T * z n) / m < T := (Int.ediv_lt_iff_lt_mul hm).mpr
      (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ hm) tp)
    change f n ∈ Finset.range T
    rw [Finset.mem_range]
    unfold f
    omega
  obtain ⟨a,ha,b,hb,hn,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.range T).card < (Finset.range (T+1)).card) maps
  rw [Finset.mem_range] at ha hb
  have h : ∃ i j, i < j ∧ j ≤ T ∧ (T * z i) / m = (T * z j) / m := by
    unfold f at he
    have := nn a
    have := nn b
    rcases lt_or_gt_of_ne hn with e | e
    · exact ⟨a,b,e,by omega,by omega⟩
    · exact ⟨b,a,e,by omega,by omega⟩
  obtain ⟨i,j,lt,le,eq⟩ := h
  have key (n : ℕ) : c * n ≡ z n [ZMOD m] := by
    unfold Int.ModEq z
    rw [Int.emod_emod]
  refine ⟨j-(i:ℤ),z j-z i,by omega,by omega,?_,?_,?_⟩
  · rw [mul_sub]
    exact (key j).sub (key i)
  all_goals
    have h1 := Int.emod_add_mul_ediv (T * z i) m
    have h2 := Int.emod_add_mul_ediv (T * z j) m
    rw [eq] at h1
    rw [mul_sub]
    have hi := Int.emod_nonneg ((T:ℤ)*z i) hm.ne'
    have hj := Int.emod_nonneg ((T:ℤ)*z j) hm.ne'
    have li := Int.emod_lt_of_pos ((T:ℤ)*z i) hm
    have lj := Int.emod_lt_of_pos ((T:ℤ)*z j) hm
    omega

theorem span (A r k C Q T : ℤ) (hk : 0 ≤ k) (hc : 0 < C)
    (ht : 0 < T) (hr : r*T ≤ C*Q) :
    ((A+r*k)/C - A/C)*T < k*Q + T := by
  have h1 : (A+r*k)/C*C ≤ A+r*k := (Int.le_ediv_iff_mul_le hc).mp le_rfl
  have h2 : A < (A/C+1)*C := (Int.ediv_lt_iff_lt_mul hc).mp (by omega)
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith [mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt h1 h2) ht,
    mul_le_mul_of_nonneg_left hr hk]

#print axioms read
#print axioms step
#print axioms span
end Lumen.ListWindow
