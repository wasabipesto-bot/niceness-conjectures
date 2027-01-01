import CSRecord
import EPCarry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

/-- Remove k positions from the right of a block of fractional digits. -/
theorem remove (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (j k : ℕ) :
    ((⌊(b:ℝ)^(j+k)*x⌋.toNat / b^k : ℕ) : ℤ) = ⌊(b:ℝ)^j*x⌋ := by
  rw [Int.natCast_ediv,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity)),
    ← Int.floor_div_natCast,Nat.cast_pow,pow_add,mul_right_comm,
    mul_div_cancel_right₀ _ (by positivity : (b:ℝ)^k ≠ 0)]

theorem place (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (hk : k < i) :
    ((⌊(b:ℝ)^i*x⌋.toNat / b^k % b : ℕ) : ℤ) = letter b (i-1-k) x := by
  have h₁ := remove hb hx (i-1-k+1) k
  have h₂ := remove hb hx (i-1-k) (k+1)
  rw [show i-1-k+1+k = i by omega] at h₁
  rw [show i-1-k+(k+1) = i by omega,pow_succ,← Nat.div_div_eq_div_mul] at h₂
  have h := congrArg (fun n : ℕ => (n:ℤ)) (Nat.mod_add_div (⌊(b:ℝ)^i*x⌋.toNat / b^k) b)
  simp only [Nat.cast_add,Nat.cast_mul] at h
  rw [letter,← h₁,← h₂]
  exact eq_sub_of_add_eq h

def written (b i : ℕ) (t : ℝ) (j : Fin (2*i)) : ℤ :=
  letter b (i-1-j.val/2) (if j.val%2 = 0 then t^2 else t^3)

theorem read_eq [NeZero b] {t : ℝ} (ht : 0 ≤ t) (j : Fin (2*i)) :
    (((readPair b i (full b i t) j).val : ℤ)) = written b i t j := by
  have hk : j.val/2 < i := by omega
  simp only [readPair,Bins.digits,full,address,Nat.cast_pow,written]
  split
  · exact place (NeZero.pos b) (sq_nonneg t) hk
  · exact place (NeZero.pos b) (pow_nonneg ht 3) hk

end Lumen.UniformTransfer
end
