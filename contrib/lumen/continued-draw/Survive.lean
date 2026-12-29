import Cap

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

theorem mask_draw (x : Lower p R r) (w : Words p R m) (hk : k+n ≤ m)
    (f : Words p R m → ℂ) :
    run x (mask x (k+n) f) n k w = if survives x w k then draw x f n k w else 0 := by
  induction n generalizing k w with
  | zero => rfl
  | succ n ih =>
    have ht : k < m := by omega
    rw [run,draw,show k+(n+1)=k+1+n by omega]
    have eq (v : Words p R m) := ih v (by omega : k+1+n ≤ m)
    simp only [eq]
    have e (a b : Fin p) := pair_gate x w ht a.val b.val
      (draw x f n (k+1) (turn w k a.val b.val))
    dsimp only at e
    simp_rw [← e]
    by_cases h : survives x w k <;> simp [h]

theorem at_stop (x : Lower p R r) (w : Words p R m) (hk : k+n ≤ m)
    (hs : survives x w k) (f : Words p R m → ℂ) :
    draw x f n k w = run x (mask x (k+n) f) n k w := by
  rw [mask_draw x w hk,ite_eq_left hs]

/-- Later proposals cannot alter a cap indicator at an already exposed depth. -/
theorem past_mask (x : Lower p R r) (w : Words p R m) {j : ℕ} (hj : j ≤ k)
    (hk : k+l ≤ m) (f : Words p R m → ℂ) :
    run x (mask x j f) l k w = mask x j (run x f l k) w := by
  induction l generalizing k w with
  | zero => rfl
  | succ l ih =>
    have eq (a b : ℕ) : survives x (turn w k a b) j ↔ survives x w j := by
      have e : agree (path x (turn w k a b)) (path x w) (2*r+2*j) :=
        fun u hu => freeze x w (by omega) a b u (by omega)
      simp only [survives,under,used_eq e]
    have h (v : Words p R m) := ih v (by omega : j ≤ k+1) (by omega)
    rw [run]
    simp only [h,mask,eq]
    by_cases hs : survives x w j
    · simp only [hs,ite_true]
      rfl
    · simp [hs]

/-- Kill through any cut, then continue freely. The displayed equality
    includes the case where the initial history already exceeds the cap. -/
theorem cut_at (x : Lower p R r) (w : Words p R m) (hk : k+n+l ≤ m)
    (f : Words p R m → ℂ) :
    run x (mask x (k+n) f) (n+l) k w =
      if survives x w k then draw x (run x f l (k+n)) n k w else 0 := by
  rw [separate x w k n l, ← mask_draw x w (by omega : k+n ≤ m)]
  apply congrArg (fun g => run x g n k w)
  funext u
  exact past_mask x u le_rfl hk f

/-- Survival through n is decided before any of the last pair's proposals. -/
theorem partial_step (x : Lower p R r) (w : Words p R m) (hk : k+n < m)
    (f : Words p R m → ℂ) :
    run x (mask x (k+n) f) (n+1) k w =
      if survives x w k then draw x (run x f 1 (k+n)) n k w else 0 :=
  cut_at x w hk f

theorem drop_last (x : Lower p R r) (w : Words p R m) (hk : k+n < m)
    (hs : survives x w k) (f : Words p R m → ℂ) (hf : ∀ v, 0 ≤ (f v).re) :
    (draw x f (n+1) k w).re ≤ (run x (mask x (k+n) f) (n+1) k w).re := by
  rw [at_stop x w (by omega : k+(n+1) ≤ m) hs]
  apply run_le
  intro v
  rw [show k+(n+1) = k+n+1 by omega]
  unfold mask
  by_cases h : survives x v (k+n+1)
  · rw [ite_eq_left h, ite_eq_left (stop_back x v _ h)]
  · rw [ite_eq_right h]
    split
    · exact hf v
    · exact le_rfl

theorem mass_zero {d : Path p R} (h : ¬ under d n) : mass d n = 0 := by
  unfold under at h
  obtain ⟨s,hs⟩ := not_forall.mp h
  unfold mass
  split
  · exact prod_eq_zero (mem_univ s) (by simp only [weight,ite_eq_right hs])
  · rfl

theorem weighted (x : Lower p R r) (w : Words p R m) (hk : k+n ≤ m)
    (f : Words p R m → ℂ) :
    (mass (path x w) (2*r+2*k) : ℂ)*draw x f n k w =
      (mass (path x w) (2*r+2*k) : ℂ)*run x (mask x (k+n) f) n k w := by
  rw [mask_draw x w hk]
  by_cases h : survives x w k
  · rw [ite_eq_left h]
  · rw [mass_zero h,Complex.ofReal_zero,zero_mul,zero_mul]

theorem drop_paid (x : Lower p R r) (w : Words p R m) (hk : k+n < m)
    (f : Words p R m → ℂ) (hf : ∀ v, 0 ≤ (f v).re) :
    let M := mass (path x w) (2*r+2*k)
    M*(draw x f (n+1) k w).re ≤ M*(draw x (run x f 1 (k+n)) n k w).re := by
  intro M
  by_cases hs : survives x w k
  · have h := drop_last x w hk hs f hf
    rw [partial_step x w hk, ite_eq_left hs] at h
    exact mul_le_mul_of_nonneg_left h (nonneg ..)
  · have hz : M = 0 := mass_zero hs
    rw [hz,zero_mul,zero_mul]

end Lumen.Continue
end
