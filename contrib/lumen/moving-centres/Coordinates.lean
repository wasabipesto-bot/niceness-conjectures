import Variation

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

variable {p R i j b : ℕ}

def step (b : ℕ) : ℝ := 2/b

theorem step_nonneg (b : ℕ) : 0 ≤ step b := by unfold step; positivity

theorem diff (h : j ≤ i) (b : ℕ) :
    density b j - density b i = ((i-j : ℕ) : ℝ)*step b := by
  rw [Nat.cast_sub h]
  unfold density step
  ring

theorem decrease (h : j ≤ i) (b : ℕ) : density b i ≤ density b j := by
  apply sub_nonneg.mp
  rw [diff h]
  exact mul_nonneg (by positivity) (step_nonneg _)

theorem strict (h : 2*i < b) : 0 < density b i := by
  have h' : 2*(i:ℝ) < b := by exact_mod_cast h
  have hb : 0 < b := by omega
  exact sub_pos.mpr ((div_lt_one (by positivity : 0 < (b:ℝ))).mpr h')

def amp (z : Test p R) : ℝ := if z.weightedCenter then ∑ a, z.w a else 1

def age (z : Test p R) (i : ℕ) (q : Fin z.arity) :=
  if z.weightedCenter then min i (z.due q) else i

def coord (z : Test p R) (i : ℕ) (q : Fin z.arity) := density (p*R) (age z i q)

/-- These are the moving factors of the centre in the step i to i+1.
    For membership of the tuple itself always use the actual deadlines. -/
def moves (z : Test p R) (i : ℕ) (q : Fin z.arity) : Prop :=
  z.weightedCenter = false ∨ i < z.due q

def active (z : Test p R) (i : ℕ) := univ.filter (moves z i)

theorem amp_range (z : Test p R) : amp z ∈ Set.Icc (0:ℝ) 1 := by
  unfold amp
  split
  · exact ⟨sum_nonneg fun a _ => z.pos a,z.sub⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem factored (z : Test p R) (i : ℕ) :
    center i z = amp z * ∏ q, coord z i q := by
  cases e : z.weightedCenter <;> simp [center,amp,coord,age,e]

theorem coord_le (z : Test p R) (q : Fin z.arity) (h : j ≤ i) :
    coord z i q ≤ coord z j q := by
  apply decrease
  unfold age
  split <;> omega

theorem coord_range (z : Test p R) (q : Fin z.arity) (h : 2*i ≤ p*R) :
    coord z i q ∈ Set.Icc (0:ℝ) 1 := by
  apply density_ok
  unfold age
  split <;> omega

theorem coord_bound (z : Test p R) (q : Fin z.arity) (h : j ≤ i) :
    coord z j q - coord z i q ≤ ((i-j : ℕ) : ℝ) * step (p*R) := by
  unfold coord
  have hl : age z j q ≤ age z i q := by unfold age; split <;> omega
  have hm : age z i q - age z j q ≤ i-j := by unfold age; split <;> omega
  rw [diff hl]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (step_nonneg _)

theorem moving (z : Test p R) (q : Fin z.arity) (hj : j ≤ i) (hm : moves z i q) :
    coord z j q = density (p*R) j ∧ coord z (i+1) q = density (p*R) (i+1) := by
  have ha : ∀ t ≤ i+1, age z t q = t := by
    intro t ht
    unfold age
    split
    next e =>
      have hd := hm.resolve_left (by simp [e])
      omega
    next => rfl
  unfold coord
  rw [ha j (by omega),ha (i+1) le_rfl]
  exact ⟨rfl,rfl⟩

theorem fixed (z : Test p R) (q : Fin z.arity) (hm : ¬moves z i q) :
    coord z (i+1) q = coord z i q := by
  simp only [moves,not_or,not_lt] at hm
  have e : z.weightedCenter = true := by cases h : z.weightedCenter <;> simp_all
  simp [coord,age,e,min_eq_right hm.2,min_eq_right (show z.due q ≤ i+1 by omega)]

theorem delta (z : Test p R) (i : ℕ) (q : Fin z.arity) :
    coord z i q - coord z (i+1) q = if moves z i q then step (p*R) else 0 := by
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := moving z q le_rfl h
    rw [h₁,h₂,diff (Nat.le_succ i)]
    simp
  next h => rw [fixed z q h,sub_self]

theorem total_delta (z : Test p R) (i : ℕ) :
    (∑ q, (coord z i q - coord z (i+1) q)) = #(active z i) * step (p*R) := by
  simp only [delta, ← sum_filter, sum_const, nsmul_eq_mul, active]

/-- Exact change of the centre, including zero test mass and arity zero. -/
theorem ratio (z : Test p R) (h : 2*i < p*R) :
    center (i+1) z =
      center i z * (density (p*R) (i+1) / density (p*R) i)^#(active z i) := by
  let t := density (p*R) (i+1) / density (p*R) i
  have e (q : Fin z.arity) :
      coord z (i+1) q = coord z i q * (if moves z i q then t else 1) := by
    split
    next hm =>
      obtain ⟨h₁,h₂⟩ := moving z q le_rfl hm
      rw [h₁,h₂]
      exact (mul_div_cancel₀ _ (strict h).ne').symm
    next hm => rw [fixed z q hm,mul_one]
  rw [factored,factored]
  simp only [e,prod_mul_distrib,← prod_filter,prod_const,active, t, mul_assoc]

end Lumen.Moving
end
