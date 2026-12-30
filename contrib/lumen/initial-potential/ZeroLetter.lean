import RemainingMass

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

open Lumen.Absolute (charge marginal ChargeBound)

/-- Deficit before deleting digit zero. -/
def deficit (z : Test p R) := amp z - ∑ a, z.w a

omit [NeZero p] [NeZero R] in
theorem weighted (z : Test p R) (h : z.weightedCenter = true) : deficit z = 0 := by
  simp [deficit,amp,h]

omit [NeZero p] [NeZero R] in
theorem deficit_nn (z : Test p R) : 0 ≤ deficit z := by
  unfold deficit amp
  split
  · exact sub_nonneg.mpr le_rfl
  · exact sub_nonneg.mpr z.sub

theorem zero_loss (z : Test p R) (x : Path p R) :
    (∑ a, z.w a) - value z 0 x ∈ Set.Icc 0 (charge z 0) := by
  unfold Moving.value Absolute.charge marginal
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun q a =>
    z.w a * (if (0 : Letter p R) = z.digits a q then (1:ℝ) else 0)), ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun a _ => by split <;> simp [z.pos a]
  apply sum_le_sum
  intro a _
  have hn (q : Fin z.arity) (_ : q ∈ univ) :
      0 ≤ z.w a * (if (0 : Letter p R) = z.digits a q then (1:ℝ) else 0) :=
    mul_nonneg (z.pos a) (by split <;> norm_num)
  split
  · simpa using sum_nonneg hn
  next h =>
    simp [alive,Adjacent.history,fresh] at h
    obtain ⟨q,hq⟩ := h
    apply le_trans _ (single_le_sum hn (mem_univ q))
    simp [hq]

theorem at_zero (z : Test p R) (x : Path p R) (hm : ChargeBound z M) :
    |dev z 0 x| ≤ deficit z + z.arity*(M/p) := by
  have hc : center 0 z = amp z := by simp [center,amp,density]
  obtain ⟨h₁,h₂⟩ := zero_loss z x
  have h₃ := h₂.trans (Absolute.charge_bound z hm 0)
  have h₄ := deficit_nn z
  rw [dev,hc]
  unfold deficit at *
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem later (z : Test p R) (x : Path p R) (hm : ChargeBound z M)
    (hi : 2*i ≤ p*R) :
    |dev z i x| ≤ deficit z + z.arity*(M/p) + i*(Taylor.stepSize z.arity M/p) := by
  have h := Absolute.earlier_block (j:=0) (n:=i) z hm (by simpa using hi)
    (d:=x) (e:=x) (fun _ _ => rfl)
  rw [zero_add] at h
  unfold Taylor.stepSize
  have ha := abs_add_le (dev z i x - dev z 0 x) (dev z 0 x)
  rw [sub_add_cancel] at ha
  linarith only [ha,h,at_zero z x hm]

end Lumen.Initial
end
