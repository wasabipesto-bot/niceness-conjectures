import TaylorRate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Taylor
open Real (exp)
open Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open Lumen.Tuple (av)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]
variable {t B D M : ℝ}

/-- Finite sufficient temperature conditions, also at t = 0. -/
def Small (p n : ℕ) (t M : ℝ) : Prop :=
  (n+1:ℝ) * |t| * (stepSize n M / p) ≤ 1 ∧ |t| + t^2 ≤ p

omit [NeZero p] in
theorem small_sign {b : Bool} (h : Small p n t M) :
    Small p n (Family.sign t b) M := by
  cases b <;> simpa [Small, Family.sign] using h

theorem from_means (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)
    (z : Test p R) (hm : Absolute.ChargeBound z M) (ha : z.arity ≤ n)
    (hi : 2*(r+k+n+1) ≤ p*R) (ht : Small p n t M) (hD : 0 ≤ D)
    (hl : av x w k n (fun v => |change z (r+k+n) (path x v)|) ≤
      Absolute.coarse n z.arity / ((p:ℝ)*R))
    (hs : |(run x (mask x (k+n) (fun v => ↑(change z (r+k+n) (path x v)))) (n+1) k w).re| ≤
      Absolute.constant n z.arity * (D+1/p) / ((p:ℝ)*R)) :
    |(run x (mask x (k+n) (fun v => ↑(deltaPay x z (r+k+n) t v))) (n+1) k w).re| ≤
      exp (t*dev z (r+k) (path x w)) * (coeff n M * (1 + |t| * D) / ((p:ℝ)*R)) := by
  have hm' := hm.1
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have ht' : (n+1:ℝ) * |t| * (2*z.arity*(M+1)/p) ≤ 1 := by
    refine le_trans ?_ ht.1
    unfold stepSize
    gcongr
  have hC : 0 ≤ Absolute.coarse n z.arity := by unfold Absolute.coarse; positivity
  have hG : 0 ≤ Absolute.constant n z.arity :=
    (show 0 ≤ 10 * Absolute.coarse n z.arity by positivity).trans (le_max_right _ _)
  rw [read_mask] at hs ⊢
  have h := masked_linear x w hk z hm hi ht'
  have he := absorb (p := (p:ℝ)) (b := (p:ℝ)*R) (P := stepSize z.arity M) (Real.exp_pos _).le
    (by unfold stepSize; positivity) hC hG (by positivity) (by positivity) hD ht.2 h hl hs
  refine he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coeff_le ha hm') (by positivity)) (by positivity))
    (Real.exp_pos _).le)

def FineInputs (z : Test p R) (d : Path p R) (j n : ℕ) (D : ℝ) :=
  let u := Family.density (p*R) j
  (∃ l u, Narrow.Windows p R n l u) ∧
    Fine.Balanced d (2*j) (2*(n+1)) u D ∧
    Avoid.WordTests p R n (Avoid.alphabet d (2*j)) u D ∧
    Tuple.distinct z ∧ Tuple.aligned z (j+n) ∧ |dev z j d| ≤ D

/-- One root, including a starting path of mass zero. -/
theorem weighted (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)
    (hc : p.Coprime R) (hp : 3*(p/2+2*(n+1)) ≤ 2*p) (hw : R ≤ p^n)
    (z : Test p R) (hm : Absolute.ChargeBound z M) (ha : z.arity ≤ n)
    (hi : 2*(r+k+n+1) ≤ p*R) (ht : Small p n t M)
    (hf : 0 < mass (path x w) (2*r+2*k) → D < 1/10 → FineInputs z (path x w) (r+k) n D) :
    let W := mass (path x w) (2*r+2*k)
    |((W : ℂ) * run x (mask x (k+n) (fun v => ↑(deltaPay x z (r+k+n) t v))) (n+1) k w).re| ≤
      W * (exp (t*dev z (r+k) (path x w)) * (coeff n M * (1 + |t| * D) / ((p:ℝ)*R))) := by
  intro W
  have hW : 0 ≤ W := Adjacent.nonneg _ _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    abs_mul,abs_of_nonneg hW]
  rcases hW.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  have hd : legal (path x w) (2*r+2*k) := by
    by_contra hbad
    exact h.ne' (by simp [W,mass,hbad])
  have hs : under (path x w) (2*r+2*k) := by
    by_contra hbad
    exact h.ne' (mass_zero hbad)
  have hD : 0 ≤ D := by
    rcases lt_or_ge D (1/10) with h'|h'
    · exact (abs_nonneg _).trans (hf h h').2.2.2.2.2
    · linarith
  have he := Absolute.four x w hk hc hd hs hp hw hi z hm D (by
    intro h' u
    rw [← Nat.mul_add]
    obtain ⟨hw',hb,hc',hz,hg,he⟩ := hf h h'
    exact ⟨hw',hb,hc',ha,hz,hg,he⟩)
  exact mul_le_mul_of_nonneg_left (from_means x w hk z hm ha hi ht hD he.2.1 he.2.2) hW

end Lumen.Taylor
end
