import Schedules
import Budget

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

def logSlots (p R n s : ℕ) := log (Fintype.card (Slot p R n s))

theorem log_nonneg (p R n s : ℕ) [NeZero R] :
    0 ≤ logSlots p R n s := by
  apply Real.log_nonneg
  exact_mod_cast Fintype.card_pos (α := Slot p R n s)

theorem log_bound {A : ℕ} (hp : 5 ≤ p) (hR : R ≤ p^A) (hs : s ≤ p*R) :
    logSlots p R n s ≤ ((A+1:ℕ)*(n+46):ℕ) * log p := by
  have h : (0:ℝ) < Fintype.card (Slot p R n s) := by
    exact_mod_cast Fintype.card_pos
  have he : (Fintype.card (Slot p R n s) : ℝ) ≤ (p:ℝ)^((A+1)*(n+46)) := by
    exact_mod_cast Family.slots hp (NeZero.pos R) hs hR
  rw [← Real.log_pow]
  exact Real.log_le_log h he

theorem pair_mono (ht : 0 ≤ t) (hu : t ≤ u) (x : ℝ) :
    exp (t*x) + exp (-t*x) ≤ exp (u*x) + exp (-u*x) := by
  rw [neg_mul,neg_mul]
  rcases le_total 0 x with h|h
  · exact Offset.paired (mul_nonneg ht h) (mul_le_mul_of_nonneg_right hu h)
  · rw [add_comm, add_comm (exp (u*x))]
    simpa only [mul_neg, neg_neg] using
      Offset.paired (mul_nonneg ht (neg_nonneg.mpr h))
        (mul_le_mul_of_nonneg_right hu (neg_nonneg.mpr h))

variable (Z : Tests p R n s) (j : ℕ) (x : Path p R)

theorem pos (t : ℝ) : 0 ≤ potential Z j t x :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem monotone (ht : 0 ≤ t) (hu : t ≤ u) :
    potential Z j t x ≤ potential Z j u x := by
  unfold potential
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  apply sum_le_sum
  intro a _
  simpa [Fintype.sum_bool,Family.sign, add_comm] using pair_mono ht hu (dev (Z a) j x)

theorem nonneg : 0 ≤ discrepancy Z j x :=
  (abs_nonneg _).trans ((Indexed.bound_iff Z).mp le_rfl (.inl (0,0)))

theorem witness (t : ℝ) : exp (t * discrepancy Z j x) ≤ potential Z j t x := by
  obtain ⟨a,ha⟩ := Indexed.attained Z j x
  rw [ha, show t * Family.sign (dev (Z a.2) j x) a.1 =
    Family.sign t a.1 * dev (Z a.2) j x by simp [Family.sign]]
  exact single_le_sum (f := fun a : Slot p R n s =>
    exp (Family.sign t a.1 * dev (Z a.2) j x)) (fun _ _ => (Real.exp_pos _).le) (mem_univ a)

/-- (7) using the attained maximum and the full signed list. -/
theorem seven (t : ℝ) (hq : 0 ≤ q) :
    q*(t*discrepancy Z j x)*potential Z j t x ≤
      q*(logSlots p R n s + 1)*potential Z j t x +
        (potential Z j ((1+q)*t) x - potential Z j t x) := by
  have hn : (0:ℝ) < Fintype.card (Slot p R n s) := by exact_mod_cast Fintype.card_pos
  have h := Offset.charge univ (fun a : Slot p R n s => Family.sign t a.1 * dev (Z a.2) j x)
    (t*discrepancy Z j x) (logSlots p R n s) q hq
    (by rw [card_univ, logSlots, Real.exp_log hn]) (witness Z j x t)
  have he (b : Bool) : Family.sign ((1+q)*t) b = (1+q)* Family.sign t b := by
    cases b <;> simp [Family.sign]
  simpa only [potential, he, mul_assoc] using h

end Lumen.Delayed
end
