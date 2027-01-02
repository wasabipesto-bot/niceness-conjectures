import SCMask

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

def InBand (q A B : ℝ) (b r : ℕ) :=
  ∀ t ∈ unit, speed q (b*B) (origin A b r) t ∈ Set.Icc (2/3:ℝ) 1

def Block (q A B : ℝ) (b u v : ℕ) := ∀ r ∈ Ico u v, InBand q A B b r

theorem freeze (p : Row q A B b) (hr : r < b) (hs : InBand q A B b r)
    (hz : z ∈ segment A B) (ha : Lumen.CurvedUnits.slope q z = a)
    (ha' : a ∈ Set.Icc (2/3:ℝ) 1) :
    Model (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r)) a (16/B) := by
  have hB := scale_pos p
  have hb : (0:ℝ) < b := by exact_mod_cast p.base
  have close (s : ℝ) (ht : s ∈ unit) := drift_bound p hr hz ht
  rw [ha] at close
  refine ⟨?_,increasing_graph p hr,?_,hs,ha',close,?_⟩
  · intro s ht
    exact (derivative (q:=q) (by positivity : 0 < (b:ℝ)*B)
      (within p (sample_mem p hr ht))).continuousAt.continuousWithinAt
  · obtain ⟨s,ht,he⟩ := chord p hr end_mem zero_lt_one
    rw [mul_one] at he
    linarith only [he,(hs s ht).2]
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · subst t
    rw [mul_zero,add_zero,sub_self,abs_zero]
    positivity
  obtain ⟨s,h1,h2⟩ := chord p hr ht e
  rw [← sub_sub, h2,← sub_mul,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans (close s h1)

end Lumen.FastChildren
end
