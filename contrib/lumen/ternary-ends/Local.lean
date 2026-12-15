import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

namespace Lumen.Ternary

def slopes : List ℤ :=
  [1, 2, 4, 5, 35, 49, 61, 73, 91, 97, 98, 104, 119, 121,
   122, 124, 139, 145, 146, 152, 170, 182, 194, 208, 238, 239, 241, 242]

def roots : List ℤ := [1, 16, 25, 31, 40, 41, 50, 56, 65, 80]

def middle (a c : ℤ) := (3*c-2*a)*a^2

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem root_table :
    ((List.range 81).map Int.ofNat).filter (fun a => decide (a^3 % 243 ∈ slopes)) = roots := by
  decide +kernel

theorem test :
    roots.all (fun a => roots.all fun c =>
      decide (a % 3 = c % 3 → a % 9 ≠ c % 9 → middle a c % 243 ∈ slopes →
          middle c a % 243 ∉ slopes)) = true := by
  decide +kernel

theorem reduce_middle (a c : ℤ) :
    middle (a%81) (c%81) % 243 = middle a c % 243 := by
  let u := a/81
  let v := c/81
  have ha : a%81 = a-81*u := by dsimp [u]; omega
  have hc : c%81 = c-81*v := by dsimp [v]; omega
  rw [ha,hc]
  change middle (a-81*u) (c-81*v) ≡ middle a c [ZMOD 243]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨a^2*v + 2*a*c*u - 2*a^2*u - 162*a*u*v - 81*c*u^2 +
    162*a*u^2 + 6561*u^2*v - 4374*u^3, ?_⟩
  unfold middle
  ring

theorem in_table (a : ℤ) (ha : a^3 % 243 ∈ slopes) : a%81 ∈ roots := by
  have h := reduce_middle a a
  have same (x : ℤ) : middle x x = x^3 := by unfold middle; ring
  simp only [same] at h
  rw [← root_table, List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨(a%81).toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩,
          decide_eq_true ?_⟩
  rw [h]
  exact ha

/-- All four segment tests together preclude the necessary 3-adic split. -/
theorem no_pair (a c : ℤ)
    (he : a % 3 = c % 3) (hn : a % 9 ≠ c % 9)
    (ha : a^3 % 243 ∈ slopes) (hc : c^3 % 243 ∈ slopes)
    (h₇ : middle a c % 243 ∈ slopes) (h₁ : middle c a % 243 ∈ slopes) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp test (a%81) (in_table a ha))
    (c%81) (in_table c hc)
  rw [← reduce_middle a c] at h₇
  rw [← reduce_middle c a] at h₁
  exact of_decide_eq_true h (by omega) (by omega) h₇ h₁

#print axioms root_table
#print axioms test
#print axioms reduce_middle
#print axioms no_pair
end Lumen.Ternary
