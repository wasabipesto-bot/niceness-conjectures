import AbsoluteMean
import TupleRate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Absolute
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i : ℕ} [NeZero p] [NeZero R]
variable {M D : ℝ}

open Lumen.Tuple (av)

/-- Coefficient for masked drift, independent of the discrepancy. -/
def constant (n a : ℕ) := max (Tuple.rateK n) (10 * coarse n a)

variable (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)
    (hc : p.Coprime R) (hd : legal (path x w) (2*r+2*k))
    (hs : under (path x w) (2*r+2*k)) (hp : 3*(p/2+2*(n+1)) ≤ 2*p)
    (hw : R ≤ p^n) (hi : 2*(r+k+n+1) ≤ p*R)
include hk hc hd hs hp hw hi

/-- No balance, word counts, distinctness or deadline alignment at large discrepancy. -/
theorem large_drift (z : Test p R) (hD : 1/10 ≤ D) :
    |(run x (mask x (k+n) (fun v => ↑(change z (r+k+n) (path x v)))) (n+1) k w).re| ≤
      10*coarse n z.arity * (D+1/p) / ((p:ℝ)*R) := by
  refine (abs_mask x w hk (fun v => change z (r+k+n) (path x v)) (k+n)).trans
    ((absolute_mean x w hk hc hd hs hp hw z hi).trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h0 : 0 ≤ coarse n z.arity := by unfold coarse; positivity
  have hm : 1 ≤ 10*(D+1/(p:ℝ)) := by linarith [show 0 ≤ 1/(p:ℝ) by positivity]
  exact (le_mul_of_one_le_right h0 hm).trans_eq (by ring)

/-- Absolute input for the quadratic remainder of the exponential. -/
theorem second_moment (z : Test p R) (hm : ChargeBound z M) :
    av x w k n (fun v => (change z (r+k+n) (path x v))^2) ≤
      (2*z.arity*(M+1)/p) * (coarse n z.arity / ((p:ℝ)*R)) := by
  let c := 2*z.arity*(M+1)/p
  have hm' := hm.1
  have h0 : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ av x w k n (fun v => c * |change z (r+k+n) (path x v)|) := by
      refine Tuple.mono x w hk fun v _ => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (pointwise z hm hi _) (abs_nonneg _)
    _ ≤ _ := by
      rw [Tuple.scale x w hk c]
      exact mul_le_mul_of_nonneg_left (absolute_mean x w hk hc hd hs hp hw z hi) h0

/-- All three inequalities of (4). Only the small branch needs the fine inputs. -/
theorem four (z : Test p R) (hm : ChargeBound z M) (D : ℝ)
    (fine : D < 1/10 →
      let u := Family.density (p*R) (r+k)
      (∃ l t, Narrow.Windows p R n l t) ∧
      Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D ∧
      Avoid.WordTests p R n (Avoid.alphabet (path x w) (2*r+2*k)) u D ∧
      z.arity ≤ n ∧ Tuple.distinct z ∧ Tuple.aligned z (r+k+n) ∧
      |dev z (r+k) (path x w)| ≤ D) :
    let Z := fun v => change z (r+k+n) (path x v)
    (∀ v, |Z v| ≤ 2*z.arity*(M+1)/p) ∧
    av x w k n (fun v => |Z v|) ≤ coarse n z.arity / ((p:ℝ)*R) ∧
    |(run x (mask x (k+n) (fun v => ↑(Z v))) (n+1) k w).re| ≤
      constant n z.arity * (D+1/p) / ((p:ℝ)*R) := by
  refine ⟨fun v => pointwise z hm hi (path x v),absolute_mean x w hk hc hd hs hp hw z hi,?_⟩
  have hD : 0 ≤ D := by
    by_cases h : D < 1/10
    · exact (abs_nonneg _).trans (fine h).2.2.2.2.2.2
    · linarith
  have cmp {c : ℝ} (h : c ≤ constant n z.arity) :
      c * (D+1/p) / ((p:ℝ)*R) ≤ constant n z.arity * (D+1/p) / ((p:ℝ)*R) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
  rcases lt_or_ge D (1/10) with h|h
  · obtain ⟨⟨l,t,hwin⟩,hb,ht,hz,hin,ha,he⟩ := fine h
    exact (Tuple.uniform_drift hc x w hk hwin hb ht z hz hin ha rfl hi he).trans
      (cmp (le_max_left _ _))
  · exact (large_drift x w hk hc hd hs hp hw hi z h).trans (cmp (le_max_right _ _))

end Lumen.Absolute
end
