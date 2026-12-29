import PathEvent

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

def pick (second : Bool) (k n : ℕ) (z : Letter p R) (F : Finset ℕ) (v : Words p R m) :=
  digit (if second then v.2 else v.1) (k+n) = z ∧
    ∀ i < n, (digit v.1 (k+i)).val ∉ F ∧ (digit v.2 (k+i)).val ∉ F

def payoff (second : Bool) (k n : ℕ) (z : Letter p R) (F : Finset ℕ) (v : Words p R m) : ℝ :=
  if pick second k n z F v then 1 else 0

def orient (second : Bool) (a b : ℕ) := if second then (b,a) else (a,b)

theorem miss (w : DigitWord p R m) (k n : ℕ) (F : Finset ℕ) :
    ¬Lumen.Narrow.hits (p*R) n F (block w k (n+1)) ↔
      ∀ i < n, (digit w (k+i)).val ∉ F := by
  unfold Lumen.Narrow.hits
  push Not
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [read_digit _ _ (by omega : i < n+1)]

theorem reverse_meets {a b c : ℕ} :
    Lumen.Narrow.meets c n a b ↔ Lumen.Narrow.meets c n b a := by
  constructor <;> rintro ⟨i,hi,j,hj,e⟩ <;> exact ⟨j,hj,i,hi,e.symm⟩

theorem identify (x : Lower p R r) (v : Words p R m)
    (hd : legal (path x v) (2*r+2*k)) (second : Bool) (n : ℕ)
    (z : Letter p R) (F : Finset ℕ) :
    (legal (path x v) (2*r+2*k+2*(n+1)) ∧ pick second k n z F v) ↔
      event (p*R) n z.val (alphabet (path x v) (2*r+2*k)) F
        (orient second (block v.1 k (n+1)) (block v.2 k (n+1))) := by
  have hl := legal_block x v k hd (le_refl (n+1))
  dsimp only at hl
  rw [hl]
  have avoid : (∀ i < n, (digit v.1 (k+i)).val ∉ F ∧ (digit v.2 (k+i)).val ∉ F) ↔
      (∀ i < n, (digit v.1 (k+i)).val ∉ F) ∧ (∀ i < n, (digit v.2 (k+i)).val ∉ F) :=
    ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩
  cases second <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true,event,pick,
    Lumen.Hits.last_digit,Fin.val_inj,miss,avoid]
  · tauto
  · rw [reverse_meets (a := block v.2 k (n+1)) (b := block v.1 k (n+1))]
    tauto

theorem restricted (x : Lower p R r) (w v : Words p R m)
    (hd : legal (path x w) (2*r+2*k)) (ha : agree (path x v) (path x w) (2*r+2*k))
    (second : Bool) (n : ℕ) (z : Letter p R) (F : Finset ℕ) :
    Lumen.Fine.restrict x (2*r+2*k+2*(n+1)) (payoff second k n z F) v =
      if event (p*R) n z.val (alphabet (path x w) (2*r+2*k)) F
          (orient second (block v.1 k (n+1)) (block v.2 k (n+1))) then 1 else 0 := by
  have h := identify x v ((legal_eq ha).mpr hd) second n z F
  rw [same_alphabet ha] at h
  simp only [Lumen.Fine.restrict,payoff,← ite_and,h]

def refMass (p R n z : ℕ) (S F : Finset ℕ) (ab : ℕ × ℕ) : ℝ :=
  (#(pairs p R n ab.1 ab.2 z S F) : ℝ) / ((p:ℝ)^(n+1) * p^(n+1))

omit [NeZero R] in
theorem average_count (hr : 0 < R) (p n A B z : ℕ) (S F : Finset ℕ) (second : Bool) :
    (𝔼 a ∈ Lumen.Narrow.words p R (n+1) 1 A, 𝔼 b ∈ Lumen.Narrow.words p R (n+1) 1 B,
      if event (p*R) n z S F (orient second a b) then (1:ℝ) else 0) =
    refMass p R n z S F (orient second A B) := by
  rw [← expect_product',expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,card_product,Lumen.Narrow.ordinary _ _ _ _ hr,Lumen.Narrow.ordinary _ _ _ _ hr,
    Nat.cast_mul,Nat.cast_pow]
  cases second
  · rfl
  · simp only [refMass,orient,ite_true]
    rw [← other_slot p R n A B z S F]
    rfl

theorem proposal (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hd : legal (path x w) (2*r+2*k)) (second : Bool)
    (z : Letter p R) (F : Finset ℕ) :
    roll (Lumen.Fine.restrict x (2*r+2*k+2*(n+1)) (payoff second k n z F)) (n+1) k w =
    refMass p R n z.val (alphabet (path x w) (2*r+2*k)) F
      (orient second (Lumen.Hits.start w.1 k) (Lumen.Hits.start w.2 k)) := by
  rw [← average_count (NeZero.pos R),← Lumen.Hits.uniform_blocks hc w hk,
    Lumen.Hits.unroll w hk,Lumen.Hits.unroll w hk]
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro b _
  exact restricted x w _ hd (freeze x w (by omega) a.val b.val) second n z F

end Lumen.Avoid
end
