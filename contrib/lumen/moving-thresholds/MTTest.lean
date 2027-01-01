import MTCuts
import MTBands

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

def depth (t : ℝ) := 3/10*(1+1/t) + 1/100
def left (t : ℝ) := 1 - t * depth t
def right (t : ℝ) := 1 - t * (1-depth t)
def rate (t : ℝ) := 2/5+19/50*t

def accept (z t y : ℝ) : ℝ :=
  if Int.fract y ≤ left t + z ∨ right t - z ≤ Int.fract y then 1 else 0

def Slopes (n : ℕ) (a : ℕ → ℝ) :=
  ∀ i ∈ range n, 2/3 ≤ a i ∧ a i ≤ 1

theorem formulas (ht : 2/3 ≤ t) :
    left t = 7/10-31/100*t ∧ right t = 13/10-69/100*t := by
  have hp : 0 < t := by linarith
  unfold left right depth
  constructor <;> field_simp <;> ring

theorem separated (ht : 2/3 ≤ t ∧ t ≤ 1) (hz : |z| ≤ 1/10) :
    0 ≤ left t + z ∧ left t + z < right t - z ∧ right t - z ≤ 1 := by
  obtain ⟨hl,hr⟩ := formulas ht.1
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hr,h1,h2,ht.1,ht.2]

theorem shifted_trend (ha : Slopes n a) (hm : Trend n a) (z : ℝ) :
    Trend n (fun i => left (a i) + z) ∧ Trend n (fun i => right (a i) - z) := by
  have ho (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) (h : a i ≤ a j) :
      left (a j) + z ≤ left (a i) + z ∧ right (a j) - z ≤ right (a i) - z := by
    obtain ⟨h1,h2⟩ := formulas (ha i hi).1
    obtain ⟨h3,h4⟩ := formulas (ha j hj).1
    constructor <;> linarith only [h,h1,h2,h3,h4]
  rcases hm with h|h
  · exact ⟨Or.inr (fun _ hi _ hj he => (ho _ hi _ hj (h hi hj he)).1),
      Or.inr (fun _ hi _ hj he => (ho _ hi _ hj (h hi hj he)).2)⟩
  exact ⟨Or.inl (fun _ hi _ hj he => (ho _ hj _ hi (h hi hj he)).1),
    Or.inl (fun _ hi _ hj he => (ho _ hj _ hi (h hi hj he)).2)⟩

theorem split_test (ht : 2/3 ≤ t ∧ t ≤ 1) (hz : |z| ≤ 1/10) (y : ℝ) :
    accept z t y - (rate t+2*z) =
    (cut true (left t + z) y - (left t + z)) -
    (cut false (right t - z) y - (right t - z)) := by
  have h := (separated ht hz).2.1
  obtain ⟨hl,hr⟩ := formulas ht.1
  have hc : cut true (left t + z) y = if Int.fract y ≤ left t + z then 1 else 0 := by
    simp [cut,le_iff_lt_or_eq]
  rw [hc]
  simp only [cut,Bool.false_eq_true,false_and,or_false,accept,rate]
  by_cases hy : Int.fract y ≤ left t + z
  · rw [ite_eq_left (Or.inl hy),ite_eq_left hy,ite_eq_left (hy.trans_lt h)]
    linarith only [hl,hr]
  rw [ite_eq_right hy]
  by_cases hu : right t - z ≤ Int.fract y
  · rw [ite_eq_left (Or.inr hu),ite_eq_right (not_lt.mpr hu)]
    linarith only [hl,hr]
  rw [ite_eq_right (not_or.mpr ⟨hy,hu⟩),ite_eq_left (lt_of_not_ge hu)]
  linarith only [hl,hr]

end Lumen.Moving
end
