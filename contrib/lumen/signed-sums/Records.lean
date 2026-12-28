import Terms

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

variable {p R a₀ c i s A n l : ℕ} [NeZero p] [NeZero R]

def block (A : ℕ) := (A+1)*((A+1)*(A+1)+A+2)+A+10

theorem atNine : block 9 = 1129 := by decide

omit [NeZero p] [NeZero R] in
theorem large (hd : Depth p i) (h : Ready p (A+1) ((A+1)*(n+46)))
    (hl : l ≤ n+1) : 2*l+7 ≤ i / (100*(A+1)) := by
  have hx : 46 ≤ (A+1)*(n+46) := by nlinarith
  have hu := (room hx h hd).2
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 100*(A+1))).mpr
  refine le_trans ?_ hu
  rw [show 2000*(A+1)*((A+1)*(n+46)) = (20*((A+1)*(n+46)))*(100*(A+1)) by ring]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem growing {t : ℝ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hs : s ≤ p*R) (hi : 2*i ≤ p*R) (hd : Depth p i)
    (h : Ready p (A+1) ((A+1)*(n+46))) (hl : 1 ≤ l) (hl' : l ≤ n+1)
    (hv : R^i*c ≡ 1 [MOD p^i]) (ht : |t| ≤ Real.exp (26 * Real.log p / 100))
    (Z : Tests p R n s) :
    (∑ x, ‖term i (i/(100*(A+1))) l c a₀ t Z x‖)^(1000*(A+1)) ≤ 1 / (p:ℝ)^i := by
  apply add_errors hp' hs hR hd h ht Z
  intro x
  let z := Z x.2
  exact deadlineA hp hp' ha ha' hc hR rfl hl (large hd h hl') hv ∅ univ z.w z.pos z.sub
    z.digits (fun _ => z.due) (sign t x.1) (center i z) (center_ok hi z)

theorem original {t : ℝ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hs : s ≤ p*R) (hi : 2*i ≤ p*R) (hd : Depth p i)
    (h : Ready p 1 (9*(800+46))) (hl : 1 ≤ l) (hl' : l ≤ 801)
    (hv : R^i*c ≡ 1 [MOD p^i]) (ht : |t| ≤ Real.exp (26 * Real.log p / 100))
    (Z : Tests p R 800 s) :
    (∑ x, ‖term i (i/100) l c a₀ t Z x‖)^1000 ≤ 1 / (p:ℝ)^i := by
  have hr : R ≤ p^8 := by
    have he : R^2 ≤ (p^8)^2 := hR.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hp.pos (by decide))
    exact le_of_not_gt fun ht => (not_lt_of_ge he) (Nat.pow_lt_pow_left ht (by decide))
  have hu : 160900 ≤ i := le_trans (by decide) (room (by decide) h hd).2
  refine add_errors (N:=1) hp' hs hr hd h ht Z ?_
  intro x
  let z := Z x.2
  exact deadline400 hp hp' ha ha' hc hR hl hl' hu hv ∅ univ z.w z.pos z.sub
    z.digits (fun _ => z.due) (sign t x.1) (center i z) (center_ok hi z)

end Lumen.Family
end
