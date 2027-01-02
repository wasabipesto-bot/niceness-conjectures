import FAWeight

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

def permit (D : Finset ℕ) (r : ℕ) := if r ∉ D then (1:ℝ) else 0

def kept (q A B : ℝ) (b : ℕ) (D : Finset ℕ) (u v : ℕ) :=
  (Ico u v).filter fun r => r ∉ D ∧
    Long (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r))

theorem as_kept (q A B : ℝ) (b : ℕ) (D : Finset ℕ) (u v : ℕ) :
    gains q A B b (permit D) u v = (#(kept q A B b D u v):ℝ) := by
  unfold gains kept
  rw [← sum_boole]
  refine sum_congr rfl fun r _ => ?_
  unfold success hit permit
  split_ifs <;> simp_all

theorem permit_weight (D : Finset ℕ) (hu : u ≤ v) :
    (v:ℝ)-u-#D ≤ weight (permit D) u v := by
  have he : weight (permit D) u v + weight (mask D) u v = (v:ℝ)-u := by
    rw [weight,weight,← sum_add_distrib]
    have h (r : ℕ) : permit D r + mask D r = 1 := by
      unfold permit mask
      split_ifs <;> simp_all
    simp only [h,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hu]
  linarith only [he,mask_weight D u v]

theorem allowed_lower (D : Finset ℕ) (p : Row q A B b) (hn : A+n ≤ B)
    (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b → Block q (A+j) B b u v →
      ∀ z ∈ segment (A+j) B, ∀ a ∈ Set.Icc (2/3:ℝ) 1, Lumen.CurvedUnits.slope q z = a →
      rate a*((v:ℝ)-u-#D) - 12*b/(T:ℝ) - 64 ≤ (#(kept q (A+j) B b D u v):ℝ) := by
  have g : Grid q A B n b (permit D) := by
    refine ⟨p.exponent,p.base,p.scale,p.low,hn,?_⟩
    intro r
    unfold permit
    split <;> norm_num
  obtain ⟨E,hE,hc,hg⟩ := good_rows g ht hb
  refine ⟨E,hE,hc,?_⟩
  intro j hj he u v hu hv hf z hz a ha hs
  have h := lower g ht hb hj (hg j hj he) hu hv hf hz hs ha
  rw [as_kept] at h
  have hm := mul_le_mul_of_nonneg_left (permit_weight D hu)
    (show 0 ≤ rate a by rw [rate]; linarith only [ha.1])
  linarith only [h,hm]

end Lumen.FastChildren
end
