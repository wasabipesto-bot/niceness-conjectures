import LastHits

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Absolute
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i : ℕ} [NeZero p] [NeZero R]
variable {M D : ℝ}

/-- Total atom weight on letter y in a single coordinate. -/
def marginal (z : Test p R) (q : Fin z.arity) (y : Letter p R) :=
  ∑ a, z.w a * (if y = z.digits a q then (1:ℝ) else 0)

def ChargeBound (z : Test p R) (M : ℝ) :=
  0 ≤ M ∧ ∀ q y, marginal z q y ≤ M/p

def charge (z : Test p R) (y : Letter p R) :=
  ∑ q, marginal z q y

omit [NeZero p] [NeZero R] in
theorem marginal_nonneg (z : Test p R) (q : Fin z.arity) (y : Letter p R) :
    0 ≤ marginal z q y := by
  exact sum_nonneg fun a _ => mul_nonneg (z.pos a) (by split <;> norm_num)

omit [NeZero p] [NeZero R] in
theorem charge_bound (z : Test p R) (hm : ChargeBound z M) (y : Letter p R) :
    charge z y ≤ z.arity * (M/p) := by
  simpa [charge] using sum_le_sum (s := univ) (fun q _ => hm.2 q y)

theorem charge_loss (z : Test p R) (i : ℕ) (d : Path p R) :
    lost z i d ∈ Set.Icc 0 (charge z (d (2*i)) + charge z (d (2*i+1))) := by
  refine ⟨sum_nonneg (fun a _ => by split; exact z.pos a; exact le_rfl),?_⟩
  unfold lost charge marginal
  rw [sum_comm (s := univ) (t := univ), sum_comm (s := univ) (t := univ)
    (f := fun q a => z.w a * (if d (2*i+1) = z.digits a q then (1:ℝ) else 0)),
    ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← sum_add_distrib]
  have pos (q : Fin z.arity) :
      0 ≤ z.w a * (if d (2*i) = z.digits a q then (1:ℝ) else 0) +
        z.w a * (if d (2*i+1) = z.digits a q then (1:ℝ) else 0) :=
    add_nonneg (mul_nonneg (z.pos a) (by split <;> norm_num))
      (mul_nonneg (z.pos a) (by split <;> norm_num))
  split
  next h =>
    obtain ⟨q,_,he⟩ := h.2
    apply le_trans _ (single_le_sum (fun q _ => pos q) (mem_univ q))
    rcases he with h|h <;> simp only [h,ite_true,mul_one] <;>
      split <;> simp [z.pos a]
  next => exact sum_nonneg fun q _ => pos q

omit [NeZero p] [NeZero R] in
theorem center_step (z : Test p R) (hi : 2*(i+1) ≤ p*R) :
    center i z - center (i+1) z ∈ Set.Icc 0 (2*z.arity/((p:ℝ)*R)) := by
  obtain ⟨h,h'⟩ := first_step z hi
  have hsize : (#(active z i) : ℝ) ≤ z.arity := by
    exact_mod_cast (card_filter_le _ _).trans (show #(univ : Finset (Fin z.arity)) ≤ z.arity by simp)
  refine ⟨h,h'.trans ?_⟩
  calc
    _ ≤ (z.arity:ℝ)*step (p*R) :=
      (mul_le_of_le_one_left (mul_nonneg (by positivity) (step_nonneg _)) (amp_range z).2).trans
        (mul_le_mul_of_nonneg_right hsize (step_nonneg _))
    _ = _ := by rw [step,Nat.cast_mul]; ring

/-- A pathwise bound, including expired coordinates and repeated letters. -/
theorem range_change (z : Test p R) (hm : ChargeBound z M) (hi : 2*(i+1) ≤ p*R)
    (d : Path p R) :
    change z i d ∈ Set.Icc (-(2*z.arity*M/p)) (2*z.arity/((p:ℝ)*R)) := by
  obtain ⟨hl,hu⟩ := charge_loss z i d
  obtain ⟨hc,hc'⟩ := center_step z hi
  have he := hu.trans (add_le_add (charge_bound z hm _) (charge_bound z hm _))
  rw [show (z.arity:ℝ)*(M/p)+z.arity*(M/p) = 2*z.arity*M/p by ring] at he
  unfold change
  constructor <;> linarith

theorem pointwise (z : Test p R) (hm : ChargeBound z M) (hi : 2*(i+1) ≤ p*R)
    (d : Path p R) :
    |change z i d| ≤ 2*z.arity*(M+1)/p := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast NeZero.pos R
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(z.arity:ℝ)) hp
    (le_mul_of_one_le_right hp.le hR)
  obtain ⟨hl,hu⟩ := range_change z hm hi d
  rw [mul_add,mul_one,add_div,abs_le]
  have hm' := hm.1
  exact ⟨(neg_le_neg (le_add_of_nonneg_right (by positivity))).trans hl,
    (hu.trans he).trans (le_add_of_nonneg_left (by positivity))⟩

/-- Bound back to the frozen history on every continuation. -/
theorem earlier_block (z : Test p R) (hm : ChargeBound z M) (hi : 2*(j+n) ≤ p*R)
    {d e : Path p R} (hd : agree d e (2*j)) :
    |dev z (j+n) d - dev z j e| ≤ n * (2*z.arity*(M+1)/p) := by
  rw [← dev_eq z hd]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ← actual_change, add_comm, add_sub_assoc]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    exact (abs_add_le ..).trans (add_le_add (pointwise z hm hi d) (ih (by omega)))

end Lumen.Absolute
end
