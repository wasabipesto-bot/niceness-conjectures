import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Orbit calculation for the replacement denominator in the all-base construction. -/
namespace Lumen.Small
open Finset

/-- The step is multiplication by b^K = 1 + p*d modulo d². -/
theorem stride (d p i : ℕ) :
    (1+p*d)^i ≡ 1+d*(p*i) [MOD d*d] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1+d*(p*i))*(1+p*d) =
        1+d*(p*(i+1)) + d*d*(p^2*i) by ring]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)) |>.trans
      (by rw [add_zero])

theorem advance (d p x i : ℕ) :
    (1+p*d)^i*x ≡ x + d*((p*x)*i) [MOD d*d] := by
  refine ((stride d p i).mul_right x).trans ?_
  rw [show (1+d*(p*i))*x = x + d*((p*x)*i) by ring]

theorem noRepeat {d p x i j : ℕ} (hd : 0 < d) (hp : d.Coprime p) (hx : d.Coprime x)
    (hi : i < d) (hj : j < d)
    (he : (1+p*d)^i*x ≡ (1+p*d)^j*x [MOD d*d]) : i = j := by
  have h := ((advance d p x i).symm.trans he).trans (advance d p x j)
  have k := Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) h
  have m := Nat.ModEq.mul_left_cancel' hd.ne' k
  exact (Nat.ModEq.cancel_left_of_coprime (hp.mul_right hx) m).eq_of_lt_of_lt hi hj

/-- All d residues of the grid are visited exactly once. -/
theorem orbit {d p x : ℕ} (hd : 0 < d) (hp : d.Coprime p) (hx : d.Coprime x) :
    (range d).image (fun i => (1+p*d)^i*x % (d*d)) =
      (range d).image (fun j => x%d + d*j) := by
  let f (i : ℕ) := (1+p*d)^i*x % (d*d)
  have hc : ((range d).image f).card = d := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj eq
    exact noRepeat hd hp hx (mem_range.mp hi) (mem_range.mp hj) eq
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    change f i ∈ _
    have bound : f i < d*d := Nat.mod_lt _ (Nat.mul_pos hd hd)
    have hmod : f i % d = x % d := by
      have h := ((Nat.mod_modEq _ (d*d)).trans (advance d p x i)).of_mul_left d
      simpa [Nat.ModEq, f] using h
    refine mem_image.mpr ⟨f i/d, mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr bound), ?_⟩
    rw [← hmod, Nat.mod_add_div]
  · exact card_image_le.trans ((card_range d).le.trans hc.ge)

def digit (b d y j : ℕ) := b*(y+d*j)/(d*d)
def below (b d y k : ℕ) := (range d).filter fun j => digit b d y j < k

/-- Count points of a shifted grid in [0,k/b). -/
theorem prefixBound {b d y k : ℕ} (hb : 0 < b) (hy : y < d) (hk : k ≤ b) :
    let n := (below b d y k).card
    k*d ≤ b*n+b ∧ b*n ≤ k*d+b := by
  have hd : 0 < d := by omega
  have hd' := Nat.mul_pos hd hd
  have hl : range (k*d/b) ⊆ below b d y k := by
    intro j hj
    have hj' := mem_range.mp hj
    have h := (Nat.le_div_iff_mul_le hb).mp (show j+1 ≤ k*d/b from hj')
    have hjd : j < d := by
      by_contra! hbad
      nlinarith
    refine mem_filter.mpr ⟨mem_range.mpr hjd, (Nat.div_lt_iff_lt_mul hd').mpr ?_⟩
    nlinarith [Nat.mul_le_mul_right d h, Nat.mul_lt_mul_of_pos_left hy hb]
  have hu : below b d y k ⊆ range (k*d/b+1) := by
    intro j hj
    have h := (Nat.div_lt_iff_lt_mul hd').mp (mem_filter.mp hj).2
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hb).mpr
    by_contra! hbad
    nlinarith [Nat.mul_lt_mul_of_pos_right hbad hd, Nat.zero_le (b*y)]
  have h1 := card_le_card hl
  have h2 := card_le_card hu
  rw [card_range] at h1 h2
  dsimp
  constructor
  · nlinarith [Nat.lt_mul_div_succ (k*d) hb, Nat.mul_le_mul_left b h1]
  · nlinarith [Nat.div_mul_le_self (k*d) b, Nat.mul_le_mul_left b h2]

/-- Discrepancy at a single digit, including digits zero and b-1. -/
theorem digitBound {b d y c : ℕ} (hy : y < d) (hc : c < b) :
    let n := ((range d).filter fun j => digit b d y j = c).card
    d ≤ b*n+2*b ∧ b*n ≤ d+2*b := by
  have H := card_filter_add_card_filter_not (s := below b d y (c+1))
    (fun j => digit b d y j < c)
  have H1 : (below b d y (c+1)).filter (fun j => digit b d y j < c) =
      below b d y c := by
    ext j
    simp only [below, mem_filter, mem_range]
    omega
  have H2 : (below b d y (c+1)).filter (fun j => ¬ digit b d y j < c) =
      (range d).filter (fun j => digit b d y j = c) := by
    ext j
    simp only [below, mem_filter, mem_range]
    omega
  rw [H1,H2] at H
  have h := congrArg (fun n => b*n) H
  obtain ⟨a,a'⟩ := prefixBound (by omega : 0 < b) hy hc.le
  obtain ⟨e,e'⟩ := prefixBound (by omega : 0 < b) hy (show c+1 ≤ b from hc)
  dsimp
  constructor <;> linarith

#print axioms noRepeat
#print axioms orbit
#print axioms digitBound
end Lumen.Small
