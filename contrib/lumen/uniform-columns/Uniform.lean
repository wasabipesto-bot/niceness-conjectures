import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/- Contributor: Lumen, model GPT-6
   Two integer steps for the uniform rectangle estimate, issue 171. -/
namespace Lumen.Uniform
open Finset

/-- One of the combinations k a - j c has magnitude strictly below c/b.
The output allows j = 0, which is important for very unequal gaps. -/
theorem approximate {a c b : ℕ} (hc : 0 < c) (ha : a ≤ c) (hb : 0 < b) :
    ∃ k j : ℕ, 0 < k ∧ k ≤ b ∧ j ≤ b ∧
      b*(k*a) < b*(j*c)+c ∧ b*(j*c) < b*(k*a)+c := by
  let u := fun i : ℕ => i*a/c
  let r := fun i : ℕ => i*a%c
  let f := fun i : ℕ => (b*r i)/c
  have maps : Set.MapsTo f ↑(range (b+1)) ↑(range b) := by
    intro i _
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hc) hb)
  obtain ⟨i,hi,l,hl,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp : #(range b) < #(range (b+1))) maps
  have aux (v w : ℕ) (h : f v = f w) : b*r v < b*r w+c := by
    have low : f w*c ≤ b*r w := Nat.div_mul_le_self _ _
    have high : b*r v < (f v+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
    rw [h,add_mul,one_mul] at high
    omega
  have ord : ∃ x y, x < y ∧ y ≤ b ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i,l,h,Nat.le_of_lt_succ (mem_range.mp hl),he⟩
    · exact ⟨l,i,h,Nat.le_of_lt_succ (mem_range.mp hi),he.symm⟩
  obtain ⟨x,y,hxy,hy,h⟩ := ord
  have hu : u x ≤ u y := Nat.div_le_div_right (Nat.mul_le_mul_right a hxy.le)
  have uy : u y ≤ y := (Nat.div_le_iff_le_mul hc).mpr
    (by have := Nat.mul_le_mul_left y ha; omega)
  refine ⟨y-x,u y-u x, by omega, by omega, by omega, ?_⟩
  have E (v : ℕ) : b*(v*a) = b*r v + b*(u v*c) := by
    have hh : v*a = r v + c*u v := (Nat.mod_add_div _ _).symm
    rw [hh,mul_add,mul_comm c]
  have eq : b*((y-x)*a) + b*r x = b*((u y-u x)*c) + b*r y := by
    have e1 : b*((y-x)*a)+b*(x*a) = b*(y*a) := by
      rw [← mul_add, ← add_mul, Nat.sub_add_cancel hxy.le]
    have e2 : b*((u y-u x)*c)+b*(u x*c) = b*(u y*c) := by
      rw [← mul_add, ← add_mul, Nat.sub_add_cancel hu]
    rw [E x,E y] at e1
    omega
  have := aux x y h
  have := aux y x h.symm
  omega

/-- The residual gap cannot be nonzero under the exclusion supplied
by the column count. -/
theorem proportional {a c b : ℕ} (ha : 0 < a) (hac : a ≤ c) (hb : 0 < b)
    (exclude : ∀ k j : ℕ, 0 < k → k ≤ b → j ≤ b →
        b*(k*a) < b*(j*c)+c → b*(j*c) < b*(k*a)+c → k*a = j*c) :
    ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ k ≤ b ∧ j ≤ b ∧ k*a = j*c := by
  obtain ⟨k,j,hk,hkb,hjb,h1,h2⟩ := approximate (ha.trans_le hac) hac hb
  have h := exclude k j hk hkb hjb h1 h2
  refine ⟨k,j,hk,?_,hkb,hjb,h⟩
  by_contra! hj
  have hh : j = 0 := by omega
  rw [hh,zero_mul] at h
  exact (Nat.mul_pos hk ha).ne' h

/-- Divide the three distances by p^d, where d is the least valuation.
u is the chosen unit. The normalized triple divisibility forces the
third point into one of the two finer classes modulo p^(e-d). -/
theorem twoClasses {p d e u v w : ℕ} (hp : p.Prime) (hd : d ≤ e)
    (hu : ¬p ∣ u) (hs : u+v = w ∨ u+w = v ∨ v+w = u)
    (ht : p^d * p^e ∣ (p^d*u)*(p^d*v)*(p^d*w)) :
    p^(e-d) ∣ p^d*v ∨ p^(e-d) ∣ p^d*w := by
  have hvw : ¬p ∣ v ∨ ¬p ∣ w := by
    by_contra! h
    apply hu
    rcases hs with h1|h2|h3
    · exact (Nat.dvd_add_left h.1).mp (h1.symm ▸ h.2 : p ∣ u+v)
    · exact (Nat.dvd_add_left h.2).mp (h2.symm ▸ h.1 : p ∣ u+w)
    · rw [← h3]; exact dvd_add h.1 h.2
  have hd' : p^e ∣ u*((p^d*v)*(p^d*w)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (k := p^d) (pow_pos hp.pos _)
    convert ht using 1
    ring
  have hh := ((hp.coprime_iff_not_dvd.mpr hu).pow_left e).dvd_of_dvd_mul_left hd'
  have h : p^(e-d) ∣ p^d*v*w := by
    apply Nat.dvd_of_mul_dvd_mul_left (k := p^d) (pow_pos hp.pos _)
    rw [mul_comm (p^d) (p^(e-d)), Nat.pow_sub_mul_pow p hd]
    convert hh using 1
    ring
  rcases hvw with hv|hw
  · right
    rw [mul_comm (p^d) v, mul_assoc] at h
    exact ((hp.coprime_iff_not_dvd.mpr hv).pow_left (e-d)).dvd_of_dvd_mul_left h
  · left
    exact ((hp.coprime_iff_not_dvd.mpr hw).pow_left (e-d)).dvd_of_dvd_mul_right h

#print axioms approximate
#print axioms proportional
#print axioms twoClasses

/-- Cardinality exclusion when the residual grid is at least B/(4b).
The two size inputs on n and M are the weakened cutoffs of §5. -/
theorem gridImpossible {b M n : ℝ} (hb : 210 ≤ b) (hM : 1 ≤ M)
    (hn : 0 ≤ n) (hl : 200*b^7 < n^2*M) (hu : M ≤ 4*b^2)
    (hg : n*M^2 ≤ (M+8*b^2)*(M+4*b)) : False := by
  have hbp : 0 < b := by linarith
  have hp : 0 < M := by linarith
  have hsq : b ≤ b^2 := by nlinarith
  have hcu : b^2 ≤ b^3 := by
    linarith only [mul_le_mul_of_nonneg_left hsq hbp.le]
  have h1 : n*M ≤ 48*b^3 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hg, mul_le_mul_of_nonneg_right hu hp.le,
      mul_le_mul_of_nonneg_left (hsq.trans hcu) hp.le,
      mul_le_mul_of_nonneg_left hcu hp.le,
      mul_le_mul_of_nonneg_left hM (show 0 ≤ b^3 by positivity)]
  have h2 := pow_le_pow_left₀ (mul_nonneg hn hp.le) h1 2
  linarith only [hl, h2, mul_le_mul_of_nonneg_left hb (show 0 ≤ b^6 by positivity),
    mul_le_mul_of_nonneg_left hM (show 0 ≤ n^2*M by positivity),
    show 0 ≤ b^6 by positivity]

/-- Reassembling the short intervals. Q = sqrt(q), D = b^(2/3),
w = 2^ω and N = bB. -/
theorem pack {m N Q M w D : ℝ} (hm : 0 ≤ m) (hN : 0 < N)
    (hQ : 0 < Q) (hd : 0 < D) (hs : N ≤ 3*M*Q^2)
    (hw : 4*w ≤ m) (hw' : 2*w ≤ D)
    (hc : m ≤ 2*N/Q + w*(1+m/D)) :
    m^2 ≤ 192*N*M := by
  have ha : w*(m/D) ≤ m/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hw' hm]
  have h : m*Q ≤ 8*N := by
    apply (le_div_iff₀ hQ).mp
    rw [show 8*N/Q = 4*(2*N/Q) by ring]
    linarith only [hw,hc,ha]
  have h2 := pow_le_pow_left₀ (mul_nonneg hm hQ.le) h 2
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hQ)).mp
  linarith only [h2, mul_le_mul_of_nonneg_left hs hN.le]

#print axioms gridImpossible
#print axioms pack
end Lumen.Uniform
