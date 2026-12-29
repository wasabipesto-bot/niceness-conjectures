import TupleMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

/-- The actual live coordinates, independent of the centre convention. -/
def live (z : Test p R) (i : ℕ) := univ.filter (fun q => i < z.due q)

def allDigits (z : Test p R) (a : Fin z.atoms) :=
  univ.image fun q => (z.digits a q).val

def touched (z : Test p R) (a : Fin z.atoms) (q : Fin z.arity)
    (i : ℕ) (second : Bool) (d : Path p R) : ℝ :=
  if alive z i d a ∧ (if second then d (2*i+1) else d (2*i)) = z.digits a q
  then 1 else 0

omit [NeZero p] [NeZero R] in
theorem live_iff (z : Test p R) (q : Fin z.arity) :
    q ∈ live z i ↔ i < z.due q := by simp [live]

omit [NeZero p] [NeZero R] in
theorem size_all (z : Test p R) (a : Fin z.atoms) : #(allDigits z a) ≤ z.arity := by
  exact card_image_le.trans (by simp)

omit [NeZero p] [NeZero R] in
theorem size_live (z : Test p R) (i : ℕ) : #(live z i) ≤ z.arity :=
  (card_filter_le _ _).trans (by simp)

theorem earlier (z : Test p R) (d : Path p R) (a : Fin z.atoms)
    (hj : j ≤ i) (h : alive z i d a) : alive z j d a := by
  intro q
  have ha := (mem_filter.mp (h q)).2
  exact mem_filter.mpr ⟨mem_univ _, ha.1, fun _ hlt => ha.2 _ (by omega)⟩

theorem fresh_live (z : Test p R) (d : Path p R) (a : Fin z.atoms)
    (h : alive z j d a) (q : Fin z.arity) (hq : q ∈ live z i) (hj : j ≤ i) :
    fresh d (2*j) (z.digits a q) := by
  have ha := (mem_filter.mp (h q)).2
  rw [min_eq_left (hj.trans (live_iff z q |>.mp hq).le)] at ha
  exact ha

theorem frozen (z : Test p R) (a : Fin z.atoms) {d e : Path p R} (h : agree d e (2*j)) :
    alive z j d a ↔ alive z j e a := by unfold alive; rw [history_eq h]

theorem survives (z : Test p R) (a : Fin z.atoms) (x : Lower p R r)
    (v : Words p R m) (h : alive z (r+k) (path x v) a)
    (ha : ∀ i < n, (digit v.1 (k+i)).val ∉ allDigits z a ∧
                    (digit v.2 (k+i)).val ∉ allDigits z a) :
    alive z (r+k+n) (path x v) a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [← Nat.add_assoc]
    refine (alive_step ..).mpr ⟨ih (fun i hi => ha i (by omega)),?_⟩
    rintro ⟨q,_,he⟩
    rw [show 2*(r+k+n) = 2*r+2*(k+n) by omega, Law.square,Law.cube] at he
    have hm : (z.digits a q).val ∈ allDigits z a := mem_image.mpr ⟨q,mem_univ _,rfl⟩
    rcases he with h₁|h₂
    · exact (ha n (Nat.lt_succ_self n)).1 (h₁.symm ▸ hm)
    · exact (ha n (Nat.lt_succ_self n)).2 (h₂.symm ▸ hm)

theorem one_letter (z : Test p R) (a : Fin z.atoms) (x : Lower p R r)
    (v : Words p R m) (q : Fin z.arity)
    (h : alive z (r+k+n) (path x v) a) (hq : q ∈ live z (r+k+n)) :
    ∀ i < n, (digit v.1 (k+i)).val ∉ ({(z.digits a q).val} : Finset ℕ) ∧
              (digit v.2 (k+i)).val ∉ ({(z.digits a q).val} : Finset ℕ) := by
  have hf := fresh_live z _ _ h q hq le_rfl
  intro i hi
  simp only [mem_singleton,Fin.val_inj]
  rw [← Law.square x v (k+i),← Law.cube x v (k+i)]
  exact ⟨hf.2 _ (by omega),hf.2 _ (by omega)⟩

theorem bounds (z : Test p R) (a : Fin z.atoms) (x : Lower p R r)
    (v : Words p R m) (q : Fin z.arity) (second : Bool)
    (h : alive z (r+k) (path x v) a) (hq : q ∈ live z (r+k+n)) :
    Avoid.payoff second k n (z.digits a q) (allDigits z a) v ≤
      touched z a q (r+k+n) second (path x v) ∧
    touched z a q (r+k+n) second (path x v) ≤
      Avoid.payoff second k n (z.digits a q) {(z.digits a q).val} v := by
  have eq : (if second then path x v (2*(r+k+n)+1) else path x v (2*(r+k+n))) =
      digit (if second then v.2 else v.1) (k+n) := by
    rw [show 2*(r+k+n) = 2*r+2*(k+n) by omega,Law.square,Law.cube]
    cases second <;> rfl
  unfold Avoid.payoff Avoid.pick touched
  rw [eq]
  have cmp (P Q : Prop) (ip : Decidable P) (iq : Decidable Q) (hp : P → Q) :
      @ite ℝ P ip 1 0 ≤ @ite ℝ Q iq 1 0 := by
    by_cases a : P
    · simp [a,hp a]
    · simp only [ite_eq_right a]
      split <;> norm_num
  constructor
  · apply cmp
    exact fun hh => ⟨survives z a x v h hh.2,hh.1⟩
  · apply cmp
    exact fun hh => ⟨hh.2,one_letter z a x v q hh.1 hq⟩

end Lumen.Tuple
end
