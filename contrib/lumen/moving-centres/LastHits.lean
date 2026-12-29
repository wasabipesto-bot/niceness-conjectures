import CentreStep
import Shared

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

open Lumen.Law Lumen.Adjacent
open Lumen.Energy (Words words)

variable {p R i j k n m r r' m' k' c c' : ℕ} [NeZero p] [NeZero R]

def alive (z : Test p R) (i : ℕ) (d : Path p R) (a : Fin z.atoms) :=
  ∀ q, z.digits a q ∈ history i d (z.due q)

def hit (z : Test p R) (i : ℕ) (d : Path p R) (a : Fin z.atoms) :=
  ∃ q, i < z.due q ∧ (d (2*i) = z.digits a q ∨ d (2*i+1) = z.digits a q)

def value (z : Test p R) (i : ℕ) (d : Path p R) :=
  ∑ a, z.w a * (if alive z i d a then (1:ℝ) else 0)

def lost (z : Test p R) (i : ℕ) (d : Path p R) :=
  ∑ a, if alive z i d a ∧ hit z i d a then z.w a else 0

def dev (z : Test p R) (i : ℕ) (d : Path p R) := value z i d - center i z

/-- Shortfall of the last-pair loss compared to the centre's decline. -/
def change (z : Test p R) (i : ℕ) (d : Path p R) :=
  (center i z - center (i+1) z) - lost z i d

theorem letter_step (d : Path p R) (t i : ℕ) (x : Letter p R) :
    x ∈ history (i+1) d t ↔ x ∈ history i d t ∧
      ¬ (i < t ∧ (d (2*i) = x ∨ d (2*i+1) = x)) := by
  simp only [history,mem_filter,mem_univ,true_and,fresh]
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨⟨hz,fun u hu => h u (by omega)⟩,?_⟩
    rintro ⟨ht,he|he⟩
    · exact h _ (by omega : 2*i < 2*min (i+1) t) he
    · exact h _ (by omega : 2*i+1 < 2*min (i+1) t) he
  · rintro ⟨⟨hz,h⟩,hne⟩
    refine ⟨hz,?_⟩
    intro u hu he
    by_cases hl : u < 2*min i t
    · exact h _ hl he
    apply hne
    refine ⟨by omega,?_⟩
    rcases (show u = 2*i ∨ u = 2*i+1 by omega) with rfl|rfl
    · exact Or.inl he
    · exact Or.inr he

theorem alive_step (z : Test p R) (i : ℕ) (d : Path p R) (a : Fin z.atoms) :
    alive z (i+1) d a ↔ alive z i d a ∧ ¬hit z i d a := by
  simp only [alive,hit,letter_step,forall_and,not_exists]

theorem exact_loss (z : Test p R) (i : ℕ) (d : Path p R) :
    value z i d - value z (i+1) d = lost z i d := by
  unfold value lost
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : alive z i d a <;> by_cases e : hit z i d a <;> simp [alive_step,h,e]

theorem actual_change (z : Test p R) (i : ℕ) (d : Path p R) :
    dev z i d + change z i d = dev z (i+1) d := by
  unfold dev change
  rw [← exact_loss]
  ring

theorem sandwich (z : Test p R) (d : Path p R) (hj : j ≤ i) (hi : 2*(i+1) ≤ p*R) :
    linear z j i - lost z i d - change z i d ∈ Set.Icc 0 (budget z j i) := by
  rw [change,show ∀ a b c : ℝ, a-b-(c-b) = a-c by intros; ring]
  exact correction z hj hi

theorem dev_eq (z : Test p R) {d e : Path p R} (hd : agree d e (2*i)) :
    dev z i d = dev z i e := by
  have eq (a : Fin z.atoms) : alive z i d a ↔ alive z i e a := by
    unfold alive
    rw [history_eq hd]
  simp only [dev,value,eq]

/-- Test on the original representatives, with its own terminal depth. -/
def payoff (z : Test p R) (i : ℕ) (t : ℝ) : Pay p R r m :=
  exponentialTest ∅ univ z.w z.digits (fun _ => z.due) t (center i z)

theorem payoff_eq (z : Test p R) (t : ℝ) (x : Lower p R r) (v : Words p R m) :
    payoff z (r+m) t x v = ↑(Real.exp (t*dev z (r+m) (path x v))) := by
  have he : statistic univ z.w z.digits (fun _ => z.due) x v =
      value z (r+m) (path x v) := by
    unfold statistic value
    apply sum_congr rfl
    intro a _
    have h : (∀ q, z.digits a q ∈ leftAt x v (z.due q)) ↔
        alive z (r+m) (path x v) a := Iff.rfl
    by_cases ha : alive z (r+m) (path x v) a
    · rw [ite_eq_left (h.mpr ha),ite_eq_left ha]
    · rw [ite_eq_right (mt h.mp ha),ite_eq_right ha]
  simp only [payoff,exponentialTest,test,empty_subset,ite_true,one_mul,dev,he]

end Lumen.Moving
end
