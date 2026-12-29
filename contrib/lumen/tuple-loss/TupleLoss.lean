import TupleHits

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

def leading (p R A : ℕ) (u : ℝ) := 2 * (A:ℝ) / ((p:ℝ)*R*u)

def tolerance (p R n A : ℕ) (u D : ℝ) :=
  2 * (A:ℝ) * singleErr p R n u D + (A:ℝ)^2 * pairErr p R n

omit [NeZero p] [NeZero R] in
theorem tol_pos (n A : ℕ) (hd : 0 ≤ D) (hu : 0 < u) : 0 ≤ tolerance p R n A u D := by
  unfold tolerance
  have hs := positive (p := p) (R := R) n hd hu
  have hp := pair_nonneg p R n
  positivity

def distinct (z : Test p R) := ∀ a, 0 < z.w a → Function.Injective (z.digits a)

variable (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
  (hk : k+(n+1) ≤ m) (hw : Narrow.Windows p R n l t)
  (h : Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
  (ht : Avoid.WordTests p R n (Avoid.alphabet (path x w) (2*r+2*k)) u D)

include hc hk hw h ht

theorem living (z : Test p R) (hz : z.arity ≤ n) (a : Fin z.atoms)
    (hin : Function.Injective (z.digits a)) (ha : alive z (r+k) (path x w) a) :
    |av x w k n (fun v => firstLoss z a (r+k+n) (path x v)) -
        leading p R #(live z (r+k+n)) u| ≤ tolerance p R n #(live z (r+k+n)) u D := by
  have lo := mono x w hk
    (f := fun v => firstLoss z a (r+k+n) (path x v))
    (g := fun v => two z a (r+k+n) (path x v))
    (fun v _ => (once z a _ (path x v) hin).1)
  have hi := mono x w hk
    (f := fun v => two z a (r+k+n) (path x v))
    (g := fun v => firstLoss z a (r+k+n) (path x v) + overlap z a (r+k+n) (path x v))
    (fun v _ => (once z a _ (path x v) hin).2)
  simp only [two,add x w hk] at lo hi
  have h₁ := abs_le.mp (slot_hit hc x w hk hw h ht z hz a ha false)
  have h₂ := abs_le.mp (slot_hit hc x w hk hw h ht z hz a ha true)
  have h₃ := double_sum hc x w hk hw h z a
  have h₄ := mul_nonneg (sq_nonneg (#(live z (r+k+n)) : ℝ)) (pair_nonneg p R n)
  unfold tolerance leading
  simp only [div_eq_mul_inv,one_mul] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [lo,hi,h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄]

theorem atom (z : Test p R) (hz : z.arity ≤ n) (a : Fin z.atoms)
    (hin : Function.Injective (z.digits a)) :
    |av x w k n (fun v => firstLoss z a (r+k+n) (path x v)) -
        leading p R #(live z (r+k+n)) u * (if alive z (r+k) (path x w) a then 1 else 0)| ≤
      tolerance p R n #(live z (r+k+n)) u D := by
  by_cases ha : alive z (r+k) (path x w) a
  · rw [ite_eq_left ha,mul_one]
    exact living hc x w hk hw h ht z hz a hin ha
  have zero (v : Words p R m) (hv : agree (path x v) (path x w) (2*(r+k))) :
      firstLoss z a (r+k+n) (path x v) = 0 := by
    apply ite_eq_right
    exact fun hh => ha ((frozen z a hv).mp (earlier z _ a (by omega) hh.1))
  have he : av x w k n (fun v => firstLoss z a (r+k+n) (path x v)) =
      av x w k n (fun _ => 0) :=
    le_antisymm (mono x w hk fun v hv => (zero v hv).le)
      (mono x w hk fun v hv => (zero v hv).ge)
  rw [he,const_av x w hk hc h,ite_eq_right ha,mul_zero,sub_zero,abs_zero]
  exact tol_pos _ _ (Fine.error_nonneg h) (by linarith [h.lo])

/-- C4.36 §5.2 with the intermediate deadlines of C4.44 §3.2. -/
theorem expected_loss (z : Test p R) (hz : z.arity ≤ n) (hin : distinct z) :
    |av x w k n (fun v => lost z (r+k+n) (path x v)) -
        leading p R #(live z (r+k+n)) u * value z (r+k) (path x w)| ≤
      tolerance p R n #(live z (r+k+n)) u D := by
  let M := leading p R #(live z (r+k+n)) u
  let E := tolerance p R n #(live z (r+k+n)) u D
  let f (a : Fin z.atoms) (v : Words p R m) := firstLoss z a (r+k+n) (path x v)
  let g (a : Fin z.atoms) := if alive z (r+k) (path x w) a then (1:ℝ) else 0
  have he : av x w k n (fun v => lost z (r+k+n) (path x v)) =
      ∑ a, z.w a * av x w k n (f a) := by
    rw [← show av x w k n (fun v => ∑ a, z.w a * f a v) =
        ∑ a, z.w a * av x w k n (f a) by
          rw [sum_av x w hk univ (fun a v => z.w a * f a v)]
          exact sum_congr rfl fun a _ => scale x w hk _ (f a)]
    simp only [lost,f,firstLoss,mul_ite,mul_one,mul_zero]
  rw [he]
  change |(∑ a, z.w a * av x w k n (f a)) - M * (∑ a, z.w a * g a)| ≤ E
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun a => z.w a * E) ?_).trans ?_
  · intro a _
    by_cases hw' : 0 < z.w a
    · rw [mul_left_comm M,← mul_sub,abs_mul,abs_of_pos hw']
      exact mul_le_mul_of_nonneg_left (atom hc x w hk hw h ht z hz a (hin a hw')) hw'.le
    · simp [le_antisymm (le_of_not_gt hw') (z.pos a)]
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (tol_pos _ _ (Fine.error_nonneg h) (by linarith [h.lo])) z.sub

end Lumen.Tuple
end
