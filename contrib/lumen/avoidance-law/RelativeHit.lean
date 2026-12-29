import CountLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

/-- Probability under the continued, square-first draw. -/
def probability (x : Lower p R r) (w : Words p R m) (k n : ℕ) (second : Bool)
    (z : Letter p R) (F : Finset ℕ) :=
  (run x (fun v => ↑(payoff second k n z F v)) (n+1) k w).re

def densityError (n p : ℕ) (D : ℝ) :=
  Lumen.Fine.err (2*(n+1)) (D + (↑(2*(n+1) : ℕ) : ℝ) / p)

def refError (p R n f : ℕ) (D : ℝ) :=
  (R:ℝ)/p^n + (3*D + (cost n f:ℝ)/p)

theorem density_nonnegative (n p : ℕ) (hD : 0 ≤ D) : 0 ≤ densityError n p D := by
  have e : 1 ≤ (3/2:ℝ)^(2*(n+1)) := one_le_pow₀ (by norm_num)
  unfold densityError Lumen.Fine.err
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr e)) (by positivity)

theorem combine {b M P E δ K : ℝ} (hb : 0 ≤ b) (hu : 0 < u) (hE : 0 ≤ E)
    (h₁ : |u^(2*(n+1))*P - M| ≤ E*M) (h₂ : b*M ≤ K) (h₃ : |b*M-u^(2*n+1)| ≤ δ) :
    |b*u*P-1| ≤ (K*E+δ) / u^(2*n+1) := by
  have hs := mul_le_mul_of_nonneg_left h₁ hb
  rw [← abs_of_nonneg hb,← abs_mul,abs_of_nonneg hb,mul_sub] at hs
  have ht : b*(E*M) ≤ K*E := by
    rw [mul_left_comm,mul_comm K]
    exact mul_le_mul_of_nonneg_left h₂ hE
  apply (le_div_iff₀ (by positivity : 0 < u^(2*n+1))).mpr
  calc
    _ = |b*(u^(2*(n+1))*P) - u^(2*n+1)| := by
      conv_lhs => rw [← abs_of_pos (show 0 < u^(2*n+1) by positivity),← abs_mul]
      rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ u (2*n+1)]
      congr 1
      ring
    _ ≤ _ := (abs_sub_le _ (b*M) _).trans (add_le_add (hs.trans ht) h₃)

theorem with_rounding (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hw : Lumen.Narrow.Windows p R n l t)
    (h : Lumen.Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
    (ht : WordTests p R n (alphabet (path x w) (2*r+2*k)) u D)
    (second : Bool) (z : Letter p R) {F : Finset ℕ}
    (hz : fresh (path x w) (2*r+2*k) z) (hf : z.val ∈ F) :
    |(p:ℝ)*R*u*probability x w k n second z F - 1| ≤
      (2*densityError n p D + refError p R n #F D) / u^(2*n+1) := by
  have hf' (v : Words p R m) : 0 ≤ payoff second k n z F v := by
    unfold payoff
    split <;> simp
  have ha := Lumen.Fine.transfer x w hk h _ hf'
  dsimp only at ha
  rw [proposal hc x w hk h.start] at ha
  obtain ⟨hb,he⟩ := reference hc
    (orient second (Lumen.Hits.start w.1 k) (Lumen.Hits.start w.2 k)) hw h ht z hz hf
  exact combine (by positivity) (by linarith [h.lo])
    (density_nonnegative n p (Lumen.Fine.error_nonneg h)) ha hb he

/-- Keep the actual scale of the reference mass in the transfer error. -/
theorem precise (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hw : Lumen.Narrow.Windows p R n l t)
    (h : Lumen.Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
    (ht : WordTests p R n (alphabet (path x w) (2*r+2*k)) u D)
    (second : Bool) (z : Letter p R) {F : Finset ℕ}
    (hz : fresh (path x w) (2*r+2*k) z) (hf : z.val ∈ F) :
    |(p:ℝ)*R*u*probability x w k n second z F - 1| ≤
      densityError n p D + (1+densityError n p D)*refError p R n #F D/u^(2*n+1) := by
  have hf' (v : Words p R m) : 0 ≤ payoff second k n z F v := by
    unfold payoff
    split <;> simp
  have ha := Lumen.Fine.transfer x w hk h _ hf'
  dsimp only at ha
  rw [proposal hc x w hk h.start] at ha
  obtain ⟨_,he⟩ := reference hc
    (orient second (Lumen.Hits.start w.1 k) (Lumen.Hits.start w.2 k)) hw h ht z hz hf
  have hu : 0 < u := by linarith [h.lo]
  have hb := sub_le_iff_le_add.mp (abs_le.mp he).2
  refine (combine (by positivity) hu (density_nonnegative n p
    (Lumen.Fine.error_nonneg h)) ha hb he).trans_eq ?_
  unfold refError
  field_simp
  ring

end Lumen.Avoid
end
