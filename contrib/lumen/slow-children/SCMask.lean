import SCRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

def mask (D : Finset ℕ) (r : ℕ) := if r ∈ D then (1:ℝ) else 0

def bad (q A B : ℝ) (b : ℕ) (D : Finset ℕ) (u v : ℕ) :=
  (Ico u v).filter fun r => r ∈ D ∧
    Supports (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r))

theorem as_count (q A B : ℝ) (b : ℕ) (D : Finset ℕ) (u v : ℕ) :
    cost q A B b (mask D) u v = (#(bad q A B b D u v):ℝ) := by
  unfold cost bad
  rw [← sum_boole]
  refine sum_congr rfl fun r _ => ?_
  unfold support flag mask
  split_ifs <;> simp_all

theorem mask_weight (D : Finset ℕ) (u v : ℕ) : weight (mask D) u v ≤ (#D:ℝ) := by
  rw [weight]
  simp only [mask,sum_boole]
  exact_mod_cast card_le_card (show (Ico u v).filter (fun i => i ∈ D) ⊆ D from
    fun _ hi => (mem_filter.mp hi).2)

theorem forbidden (D : Finset ℕ) (p : Row q A B b) (hn : A+n ≤ B)
    (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b →
      ∀ z ∈ segment (A+j) B, ∀ a ∈ Set.Icc (2/3:ℝ) 1, Lumen.CurvedUnits.slope q z = 1/a →
      (#(bad q (A+j) B b D u v):ℝ) ≤ rate a/a * #D + 12*b/(T:ℝ) + 128/5 := by
  have g : Grid q A B n b (mask D) := by
    refine ⟨p.exponent,p.base,p.scale,p.low,hn,?_⟩
    intro r
    unfold mask
    split <;> norm_num
  obtain ⟨E,hE,hc,hg⟩ := slow_units g ht hb
  refine ⟨E,hE,hc,?_⟩
  intro j hj he u v hu hv z hz a ha hs
  have h := hg j hj he u v hu hv z hz a ha hs
  rw [as_count] at h
  have hp : 0 < a := by linarith only [ha.1]
  have hm := mul_le_mul_of_nonneg_left (mask_weight D u v)
    (show 0 ≤ rate a / a by unfold rate; positivity)
  linarith only [h,hm]

end Lumen.SlowChildren
end
