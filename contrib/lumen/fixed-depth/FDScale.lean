import PCSeeds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FixedDepth
open Real Finset Lumen.FirstMass Lumen.FirstClean Lumen.ParentCount Lumen.CurvedUnits
open scoped Classical
variable {q : ℝ} {b j n T : ℕ} {D : Finset ℕ} {x : Node}

def param (n : ℕ) : ℕ := max 60000 (20^(n-1))

def minBase (n : ℕ) : ℕ :=
  max ((700*(10000^2)^4)^2) (max ((32*(param n)^4)^5) (1000*(1000+4*n)))

theorem first_bound (hb : minBase n ≤ b) : threshold ≤ b := by
  have h : (700*(10000^2)^4)^2 ≤ b := (max_le_iff.mp hb).1
  unfold threshold
  exact_mod_cast h

theorem at_least (hb : minBase n ≤ b) : 10000 ≤ b := by
  exact_mod_cast large (first_bound hb)

theorem enough (hj : j < n) : (400:ℝ)^j ≤ (param n:ℝ)^2 := by
  have h : 20^j ≤ param n :=
    le_trans (Nat.pow_le_pow_right (by decide) (show j ≤ n-1 by omega)) (le_max_right _ _)
  have h' : (20:ℝ)^j ≤ param n := by exact_mod_cast h
  calc
    (400:ℝ)^j = ((20:ℝ)^j)^2 := by rw [← pow_mul,mul_comm j,pow_mul]; norm_num
    _ ≤ _ := by gcongr

theorem step_budget (hb : minBase n ≤ b) (hd : (#D:ℝ) ≤ 3/10*b)
    (hj : 1 ≤ j) (hn : j < n) : Budget (param n) b (b^j) j D := by
  obtain ⟨hg,hm⟩ := max_le_iff.mp (max_le_iff.mp hb).2
  have h := at_least hb
  refine ⟨le_max_left _ _,hg,?_,hd,by omega⟩
  calc
    b = b^1 := (pow_one b).symm
    _ ≤ b^j := Nat.pow_le_pow_right (by omega) hj

end Lumen.FixedDepth
end
