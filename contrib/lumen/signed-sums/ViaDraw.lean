import Records
import Equation

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical
open Lumen.Law

variable {p R a₀ c i s A n l m : ℕ} [NeZero p] [NeZero R]

def pairedGap (i m l c a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) (x : Slot p R n s) :=
  let z := Z x.2
  gap p R (i-m) m (m-l) c a₀ (exponentialTest ∅ univ z.w z.digits (fun _ => z.due)
    (sign t x.1) (center i z))

theorem replace (hc : p.Coprime R) (hv : R^i*c ≡ 1 [MOD p^i]) (hm : m ≤ i) (hl : l < m)
    (t : ℝ) (Z : Tests p R n s) :
    pairedGap i m l c a₀ t Z = term i m l c a₀ t Z := by
  funext x
  have hu : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [Nat.sub_add_cancel hm]
  let z := Z x.2
  exact timed_gap (l:=l) hc hu (by omega) a₀ ∅ (notMem_empty _)
    univ z.w z.digits (fun _ => z.due) (sign t x.1) (center i z)

theorem signed_original {K : ℝ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hs : s ≤ p*R) (hi : 2*i ≤ p*R) (hd : Depth p i)
    (h : Ready p 1 (9*(800+46))) (hl : 1 ≤ l) (hl' : l ≤ 801)
    (hv : R^i*c ≡ 1 [MOD p^i]) (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100)
    (Z : Tests p R 800 s) (j : ℕ) :
    (∑ x, ‖pairedGap i (i/100) l c a₀ (temperature p (p*R) s j K) Z x‖)^1000 ≤
      1 / (p:ℝ)^i := by
  have hu : 160900 ≤ i := le_trans (by decide) (room (by decide) h hd).2
  rw [replace hc hv (Nat.div_le_self _ _) (by omega : l < i/100)]
  exact original hp hp' ha ha' hc hR hs hi hd h hl hl' hv
    (schedule_ok (j:=j) (Nat.mul_pos hp.pos (NeZero.pos R)) hs hk hk') Z

theorem signed_variable {K : ℝ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hs : s ≤ p*R) (hi : 2*i ≤ p*R) (hd : Depth p i)
    (h : Ready p (A+1) ((A+1)*(block A+46))) (hl : 1 ≤ l) (hl' : l ≤ block A+1)
    (hv : R^i*c ≡ 1 [MOD p^i]) (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100)
    (Z : Tests p R (block A) s) (j : ℕ) :
    (∑ x, ‖pairedGap i (i/(100*(A+1))) l c a₀ (temperature p (p*R) s j K) Z x‖)^(1000*(A+1))
      ≤ 1 / (p:ℝ)^i := by
  have hu := large hd h hl'
  rw [replace hc hv (Nat.div_le_self _ _) (by omega : l < i/(100*(A+1)))]
  exact growing hp hp' ha ha' hc hR hs hi hd h hl hl' hv
    (schedule_ok (j:=j) (Nat.mul_pos hp.pos (NeZero.pos R)) hs hk hk') Z

end Lumen.Family
end
