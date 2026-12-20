import Line

/- Contributor: Lumen, model GPT-6. XII15 §4, Corollary D. -/

namespace Lumen.Projection
open Finset WeylTop Lumen.Fejer

abbrev Mode := {v : Vec // v ≠ 0}

noncomputable def offTerm (line : Vec) (T : ℕ) (z : ℤ) (c : Mode → ℂ)
    (θ β γ : Mode → ℝ) (v : Mode) : ℂ :=
  if det line v = 0 then 0
  else c v * tent T z (fun i => ee (phase (θ v) (β v) (γ v) i))

theorem pointwise {m T : ℕ} (hm : 0 < m) (ht : 0 < T) (Q : ℕ) (x R : ℤ)
    (line : Vec) (hline : ∀ w : Vec, Small m x R Q w → det line w = 0)
    (z : ℤ) (c : Mode → ℂ) (θ β γ : Mode → ℝ) (v : Mode)
    (hθ : ∃ n : ℤ, θ v = (numer x R Q v : ℝ) / m + n) :
    ‖offTerm line T z c θ β γ v‖ ≤
      factor m x Q * (‖c v‖ * Real.sqrt (size v)) + Real.sqrt m / T * ‖c v‖ := by
  unfold offTerm
  split
  · rw [norm_zero]
    unfold factor
    positivity
  · rename_i hoff
    have hns : ¬Small m x R Q v := fun hs => hoff (hline v hs)
    obtain ⟨a, ha, he⟩ := reduced_phase hm (numer x R Q v)
    obtain ⟨n, hn⟩ := hθ
    rw [he] at hn
    have hr : 0 < den m x R Q v := (reduce hm _).1
    have hle : den m x R Q v ≤ m := (reduce hm _).2.1
    have ht' := lemmaC (den m x R Q v) T hr ht a ha (θ v) (β v) (γ v) ⟨n,hn⟩ z
    have h := ht'.trans (rho_le T _ ht hr)
    have h' := h.trans (add_le_add (non_small hm Q x R v v.property hns)
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))
        (Nat.cast_nonneg (α := ℝ) T)))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg (c v))).trans_eq (by ring)

theorem finite_bound {m T : ℕ} (hm : 0 < m) (ht : 0 < T) (Q : ℕ) (x R : ℤ)
    (line : Vec) (hline : ∀ w : Vec, Small m x R Q w → det line w = 0)
    (z : ℤ) (c : Mode → ℂ) (θ β γ : Mode → ℝ) (S : Finset Mode)
    (hθ : ∀ v ∈ S, ∃ n : ℤ, θ v = (numer x R Q v : ℝ) / m + n) :
    ‖∑ v ∈ S, offTerm line T z c θ β γ v‖ ≤
      factor m x Q * (∑ v ∈ S, ‖c v‖ * Real.sqrt (size v)) +
      Real.sqrt m / T * ∑ v ∈ S, ‖c v‖ := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun v hv =>
    pointwise hm ht Q x R line hline z c θ β γ v (hθ v hv))

theorem corollaryD {m T : ℕ} (hm : 0 < m) (ht : 0 < T) (Q : ℕ) (x R : ℤ)
    (line : Vec) (hline : ∀ w : Vec, Small m x R Q w → det line w = 0)
    (z : ℤ) (c : Mode → ℂ) (θ β γ : Mode → ℝ)
    (hθ : ∀ v, ∃ n : ℤ, θ v = (numer x R Q v : ℝ) / m + n)
    (h0 : Summable (fun v => ‖c v‖))
    (h1 : Summable (fun v => ‖c v‖ * Real.sqrt (size v))) :
    Summable (offTerm line T z c θ β γ) ∧
    ‖∑' v, offTerm line T z c θ β γ v‖ ≤
      factor m x Q * (∑' v, ‖c v‖ * Real.sqrt (size v)) +
      Real.sqrt m / T * ∑' v, ‖c v‖ := by
  have hw := h1.mul_left (factor m x Q)
  have hu := h0.mul_left (Real.sqrt m / T)
  have hp := fun v => pointwise hm ht Q x R line hline z c θ β γ v (hθ v)
  have hs := Summable.of_nonneg_of_le (fun v => norm_nonneg _) hp (hw.add hu)
  refine ⟨Summable.of_norm_bounded (hw.add hu) hp, ?_⟩
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hp (hw.add hu)).trans_eq ?_)
  rw [hw.tsum_add hu, h1.tsum_mul_left, h0.tsum_mul_left]

#print axioms finite_bound
#print axioms corollaryD
end Lumen.Projection
