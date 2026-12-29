import AbsoluteStep
import TupleMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Absolute
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i : ℕ} [NeZero p] [NeZero R]
variable {M D : ℝ}

open Lumen.Tuple (av)

variable (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)
include hk

/-- Bound the expected charge by the largest single-letter probability.
This estimate uses only the total mass of the test. -/
theorem expected_charge (z : Test p R) (Y : Words p R m → Letter p R)
    {c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ y, av x w k n (fun v => if Y v = y then 1 else 0) ≤ c) :
    av x w k n (fun v => charge z (Y v)) ≤ z.arity*c := by
  have bound (q : Fin z.arity) : av x w k n (fun v => marginal z q (Y v)) ≤ c := by
    unfold marginal
    rw [Tuple.sum_av x w hk univ (fun a v => z.w a * (if Y v = z.digits a q then 1 else 0))]
    calc
      _ ≤ ∑ a, z.w a * c := by
        refine sum_le_sum fun a _ => ?_
        rw [Tuple.scale x w hk]
        exact mul_le_mul_of_nonneg_left (hy _) (z.pos a)
      _ ≤ c := by rw [← sum_mul]; exact mul_le_of_le_one_left hc z.sub
  unfold charge
  rw [Tuple.sum_av x w hk univ (fun q v => marginal z q (Y v))]
  simpa using sum_le_sum (s := univ) (fun q _ => bound q)

theorem abs_mask (f : Words p R m → ℝ) (l : ℕ) :
    |(run x (mask x l (fun v => ↑(f v))) (n+1) k w).re| ≤
      av x w k n (fun v => |f v|) := by
  let g (v : Words p R m) := if Continue.survives x v l then f v else 0
  have eq : mask x l (fun v => ↑(f v)) = fun v => (g v : ℂ) := by
    funext v
    simp [mask,g,apply_ite Complex.ofReal]
  rw [eq]
  change |av x w k n g| ≤ _
  have h (v) : |g v| ≤ |f v| := by unfold g; split; exact le_rfl; simp
  rw [abs_le]
  refine ⟨?_,Tuple.mono x w hk fun v _ => (abs_le.mp (h v)).2⟩
  have he := Tuple.mono x w hk (f := fun v => (-1)*|f v|) (g := g)
    (fun v _ => by simpa using (abs_le.mp (h v)).1)
  rwa [Tuple.scale x w hk, neg_one_mul] at he

variable (hc : p.Coprime R) (hd : legal (path x w) (2*r+2*k))
    (hs : under (path x w) (2*r+2*k)) (hp : 3*(p/2+2*(n+1)) ≤ 2*p)
    (hw : R ≤ p^n)
include hc hd hs hp hw

omit hw in
theorem normalized (u : ℝ) : av x w k n (fun _ => u) = u := by
  have he := Tuple.scale x w hk u (fun _ => 1)
  simpa only [mul_one,av,Complex.ofReal_one,Hits.total x w hk hd hs hp hc,
    Complex.one_re] using he

theorem expected_lost (z : Test p R) :
    av x w k n (fun v => lost z (r+k+n) (path x v)) ≤
      4*(3:ℝ)^(2*(n+1))*z.arity/((p:ℝ)*R) := by
  let c := (3:ℝ)^(2*(n+1))*(2/↑(p*R : ℕ))
  have cx : ∀ y, av x w k n (fun v => if digit v.1 (k+n) = y then 1 else 0) ≤ c :=
    fun y => by
      simpa only [av,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using
        (Hits.final_hits hc x w hk hd hs hp hw y y).2.1
  have cy : ∀ y, av x w k n (fun v => if digit v.2 (k+n) = y then 1 else 0) ≤ c :=
    fun y => by
      simpa only [av,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using
        (Hits.final_hits hc x w hk hd hs hp hw y y).2.2.1
  have h0 : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ av x w k n (fun v => charge z (digit v.1 (k+n)) + charge z (digit v.2 (k+n))) := by
      refine Tuple.mono x w hk fun v _ => ?_
      have h := (charge_loss z (r+k+n) (path x v)).2
      rw [show 2*(r+k+n)=2*r+2*(k+n) by omega,Law.square,Law.cube] at h
      exact h
    _ ≤ z.arity*c+z.arity*c := by
      rw [Tuple.add x w hk]
      exact add_le_add (expected_charge x w hk z (fun v => digit v.1 (k+n)) h0 cx)
        (expected_charge x w hk z (fun v => digit v.2 (k+n)) h0 cy)
    _ = _ := by unfold c; rw [Nat.cast_mul]; ring

def coarse (n a : ℕ) : ℝ := (2+4*(3:ℝ)^(2*(n+1)))*a

/-- E |Z| on the continued draw, including paths that cross the cap. -/
theorem absolute_mean (z : Test p R) (hi : 2*(r+k+n+1) ≤ p*R) :
    av x w k n (fun v => |change z (r+k+n) (path x v)|) ≤
      coarse n z.arity / ((p:ℝ)*R) := by
  let i := r+k+n
  let c := 2*z.arity/((p:ℝ)*R)
  calc
    _ ≤ av x w k n (fun v => c + lost z i (path x v)) := by
      refine Tuple.mono x w hk fun v _ => ?_
      apply (abs_sub ..).trans
      rw [abs_of_nonneg (center_step z hi).1,abs_of_nonneg (charge_loss z i (path x v)).1]
      exact add_le_add (center_step z hi).2 le_rfl
    _ = c + av x w k n (fun v => lost z i (path x v)) := by
      rw [Tuple.add x w hk (fun _ => c), normalized x w hk hc hd hs hp]
    _ ≤ _ := (add_le_add le_rfl (expected_lost x w hk hc hd hs hp hw z)).trans_eq
      (by unfold c coarse; ring)

end Lumen.Absolute
end
