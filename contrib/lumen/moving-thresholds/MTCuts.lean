import FLCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

def cut (c : Bool) (t y : ℝ) : ℝ :=
  if Int.fract y < t ∨ c = true ∧ Int.fract y = t then 1 else 0

def Fixed (n : ℕ) (x : ℕ → ℝ) (E : ℝ) :=
  ∀ u v : ℕ, u ≤ v → v ≤ n → ∀ c : Bool, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |∑ i ∈ Ico u v, (cut c t (x i)-t)| ≤ E

theorem increasing (c : Bool) (hz : t ≤ z) (y : ℝ) : cut c t y ≤ cut c z y := by
  unfold cut
  split_ifs with h h' h' <;> norm_num
  rcases h with h|⟨hc,he⟩
  · exact False.elim (h' (Or.inl (h.trans_le hz)))
  rcases hz.eq_or_lt with e|hlt
  · exact False.elim (h' (Or.inr ⟨hc,he.trans e⟩))
  exact False.elim (h' (Or.inl (he.trans_lt hlt)))

theorem arc_cut (c : Bool) (t : ℝ) : Arc 0 t (cut c t) := by
  constructor
  · intro y
    unfold cut
    split <;> norm_num
  · intro y hy
    rw [sub_zero] at hy
    exact ite_eq_right (by rintro (h|⟨_,h⟩) <;> linarith)
  intro y _ hy
  rw [sub_zero] at hy
  exact ite_eq_left (Or.inl hy)

theorem fixed_grid (w : Window A b n) (hq : q = 3/2 ∨ q = 2/3)
    (ht : 0 < T) (hb : (700*(T:ℝ)^4)^2 ≤ b) :
    Fixed n (sample q A b) (12*b/T) := by
  have hp : 0 ≤ 12*b/(T:ℝ) := by have := w.size; positivity
  intro u v hu hv c t hl hr
  rcases hu.eq_or_lt with h|h
  · simpa [h] using hp
  have w' : Window (A+u) b (v-u) := by
    refine ⟨w.size,w.lo.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    have hw := w.hi
    rw [point,mul_one] at hw ⊢
    have he : (u:ℝ)+((v-u-1:ℕ):ℝ) ≤ ((n-1:ℕ):ℝ) := by
      exact_mod_cast (show u+(v-u-1) ≤ n-1 by omega)
    linarith only [he,hw]
  rw [sum_Ico_eq_sum_range,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm _ t]
  simpa only [sample,Nat.cast_add,add_assoc] using first_level w' hq ht hb hl hr (arc_cut c t)

end Lumen.Moving
end
