import TupleOverlap

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

def singleErr (p R n : ℕ) (u D : ℝ) :=
  Avoid.constant n * (D+1/p) / ((p:ℝ)*R*u)

def pairErr (p R n : ℕ) :=
  (3:ℝ)^(2*(n+1)) * ((2/↑(p*R:ℕ)) * (2/↑(p*R:ℕ)))

omit [NeZero p] [NeZero R] in
theorem positive (n : ℕ) (hd : 0 ≤ D) (hu : 0 < u) : 0 ≤ singleErr p R n u D := by
  have hv : 0 ≤ (3/2:ℝ)^(2*(n+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold singleErr Avoid.constant
  positivity

omit [NeZero p] [NeZero R] in
theorem pair_nonneg (p R n : ℕ) : 0 ≤ pairErr p R n := by unfold pairErr; positivity

omit [NeZero p] [NeZero R] in
theorem squeeze {b L y H E : ℝ} (hb : 0 < b)
    (hl : |b*L-1| ≤ E) (hh : |b*H-1| ≤ E) (hy : L ≤ y) (hz : y ≤ H) :
    |y-1/b| ≤ E/b := by
  rw [le_div_iff₀ hb,mul_comm,← abs_of_pos hb,← abs_mul,abs_of_pos hb,
    mul_sub,mul_div_cancel₀ _ hb.ne']
  exact abs_le.mpr ⟨(abs_le.mp hl).1.trans (sub_le_sub_left' hy hb),
    (sub_le_sub_left' hz hb).trans (abs_le.mp hh).2⟩
where
  sub_le_sub_left' {L y : ℝ} (hy : L ≤ y) (hb : 0 < b) : b*L-1 ≤ b*y-1 :=
    sub_le_sub (mul_le_mul_of_nonneg_left hy hb.le) le_rfl

variable (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
  (hk : k+(n+1) ≤ m) (hw : Narrow.Windows p R n l t)
  (h : Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
  (ht : Avoid.WordTests p R n (Avoid.alphabet (path x w) (2*r+2*k)) u D)

include hc hk hw h ht

theorem single_hit (z : Test p R) (hz : z.arity ≤ n) (a : Fin z.atoms)
    (ha : alive z (r+k) (path x w) a) (q : Fin z.arity) (hq : q ∈ live z (r+k+n))
    (second : Bool) :
    |av x w k n (fun v => touched z a q (r+k+n) second (path x v)) - 1/((p:ℝ)*R*u)| ≤
      singleErr p R n u D := by
  have hf := fresh_live z _ _ ha q hq (by omega)
  rw [Nat.mul_add] at hf
  have he (F : Finset ℕ) := Avoid.estimate_five hc x w hk hw h ht second (z.digits a q) (F := F) hf
  have hu : 0 < u := by linarith [h.lo]
  have h₁ := he (F := allDigits z a) (mem_image.mpr ⟨q,mem_univ _,rfl⟩)
    ((size_all z a).trans hz)
  have h₂ := he (F := {(z.digits a q).val}) (mem_singleton_self _) (by
    rw [card_singleton]; have := q.isLt; omega)
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  refine squeeze (by positivity) h₁ h₂ ?_ ?_
  · apply mono x w hk
    exact fun v hv => (bounds z a x v q second ((frozen z a hv).mpr ha) hq).1
  · apply mono x w hk
    exact fun v hv => (bounds z a x v q second ((frozen z a hv).mpr ha) hq).2

theorem slot_hit (z : Test p R) (hz : z.arity ≤ n) (a : Fin z.atoms)
    (ha : alive z (r+k) (path x w) a) (second : Bool) :
    |av x w k n (fun v => slot z a (r+k+n) (path x v) second)
        - #(live z (r+k+n)) * (1/((p:ℝ)*R*u))| ≤
      #(live z (r+k+n)) * singleErr p R n u D := by
  let s := live z (r+k+n)
  let f := fun q (v : Words p R m) => touched z a q (r+k+n) second (path x v)
  rw [show av x w k n (fun v => slot z a (r+k+n) (path x v) second) =
      ∑ q ∈ s, av x w k n (f q) from sum_av x w hk s f]
  have hh := abs_sum_le_sum_abs (fun q => av x w k n (f q) - 1/((p:ℝ)*R*u)) s
  have hh' := hh.trans (sum_le_sum (g := fun _ => singleErr p R n u D)
    (fun q hq => single_hit hc x w hk hw h ht z hz a ha q hq second))
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul] using hh'

omit ht in
theorem double_hit (z : Test p R) (a : Fin z.atoms) (q q' : Fin z.arity) :
    av x w k n (fun v => pair z a (r+k+n) (path x v) q q') ≤ pairErr p R n := by
  have hc' := Fine.no_cap h (Nat.zero_le _)
  rw [Nat.add_zero] at hc'
  have hh := (Hits.final_hits hc x w hk h.start hc' (by have := h.budget; omega)
    (Avoid.width (NeZero.pos R) hw) (z.digits a q) (z.digits a q')).2.2.2
  simp only [av,pair,show 2*(r+k+n) = 2*r+2*(k+n) by omega, Law.square,Law.cube,
    apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]
  exact hh

omit ht in
theorem double_sum (z : Test p R) (a : Fin z.atoms) :
    av x w k n (fun v => overlap z a (r+k+n) (path x v)) ≤
      (#(live z (r+k+n)) : ℝ) ^ 2 * pairErr p R n := by
  let s := live z (r+k+n)
  let f := fun q q' (v : Words p R m) => pair z a (r+k+n) (path x v) q q'
  rw [show av x w k n (fun v => overlap z a (r+k+n) (path x v)) =
    ∑ q ∈ s, av x w k n (fun v => ∑ q' ∈ s, f q q' v) from
    sum_av x w hk s (fun q v => ∑ q' ∈ s, f q q' v)]
  simp_rw [sum_av x w hk s (f _)]
  refine (sum_le_sum (g := fun _ => ∑ _q' ∈ s, pairErr p R n)
    (fun q _ => sum_le_sum fun q' _ => double_hit hc x w hk hw h z a q q')).trans_eq ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

end Lumen.Tuple
end
