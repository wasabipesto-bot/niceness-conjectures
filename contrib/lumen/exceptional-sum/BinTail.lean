import Growth
import MassLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable (extra : Extras p R) (v : ℕ → ℕ) (a₀ : ℕ) (K : ℝ)

theorem detect (x : Path p R) (hj : j ≤ s) (h : Adjacent.bad x j) :
    1/10 ≤ discrepancy (family n s extra) j x := by
  obtain ⟨c,hc⟩ := h
  have he := (Indexed.bound_iff (family n s extra) (j:=j) (d:=x)).mp le_rfl
    (.inl (c,⟨s,by omega⟩))
  change |value (Indexed.bin p R c s) j x - center j (Indexed.bin p R c s)| ≤ _ at he
  rw [Indexed.bin_value,Indexed.bin_center,min_eq_left hj] at he
  unfold Adjacent.density Adjacent.fraction at hc
  unfold Family.density at he
  rw [Nat.cast_mul] at he
  linarith [(abs_le.mp he).1]

def floorTemp (p : ℕ) := exp (log p / 4)

theorem exceptional_le (n : ℕ) (hk : 0 ≤ K) (hj : 1 ≤ j) (hs : j ≤ s) :
    exceptional p R j (v j) a₀ ≤ A (family n s extra) v a₀ K j / exp (floorTemp p / 10) := by
  let Z := family n s extra
  let t := temp p R s K j
  have ht : floorTemp p ≤ t := by
    have h := cooling p R s hk hs
    simpa [t,temp,temperature,floorTemp] using h
  have ht' : 0 ≤ floorTemp p := (Real.exp_pos _).le
  rw [le_div_iff₀ (Real.exp_pos _), A,level,ite_eq_right (by omega)]
  unfold exceptional nu
  rw [expect_mul]
  apply expect_le_expect
  intro a _
  let x := rootPath p R j 0 (v j) (a₀+p*a.val)
  change (if Adjacent.bad x j then mass x (2*j) else (0:ℝ)) * _ ≤
    mass x (2*j)*potential Z j t x
  split
  · rename_i h
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_)
      (witness Z j x t)) (Adjacent.nonneg _ _)
    rw [div_eq_mul_one_div]
    exact mul_le_mul ht (detect extra x hs h) (by norm_num) (ht'.trans ht)
  · rw [zero_mul]
    exact mul_nonneg (Adjacent.nonneg _ _) (pos _ _ _ _)

end Lumen.Tail
end
