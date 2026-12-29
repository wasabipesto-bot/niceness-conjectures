import Completion

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Completions
open Finset Lumen.Narrow
open scoped BigOperators Classical

variable {p R n A B k t z : ℕ} {S F : Finset ℕ}
variable {b x y v w : ℕ}

def good (b n : ℕ) (S : Finset ℕ) (x : ℕ) :=
  (∀ i < n, digit b i x ∈ S) ∧ ¬repeats b n x

def early (b n : ℕ) (S F : Finset ℕ) (xy : ℕ × ℕ) :=
  good b n S xy.1 ∧ good b n S xy.2 ∧ clean b n F xy

def event (b n z : ℕ) (S F : Finset ℕ) (xy : ℕ × ℕ) :=
  digit b n xy.1 = z ∧ good b (n+1) S xy.1 ∧ good b (n+1) S xy.2 ∧
  ¬meets b (n+1) xy.1 xy.2 ∧ ¬hits b n F xy.1 ∧ ¬hits b n F xy.2

def letters (b n x : ℕ) := (range n).image (fun i => digit b i x)

def blocked (b n z : ℕ) (xy : ℕ × ℕ) :=
  insert z (letters b n xy.1 ∪ letters b n xy.2)

theorem size (b n z : ℕ) (xy : ℕ × ℕ) : #(blocked b n z xy) ≤ 2*n+1 := by
  have h (x : ℕ) : #(letters b n x) ≤ n := card_image_le.trans_eq (card_range n)
  unfold blocked
  apply (card_insert_le _ _).trans
  have := (card_union_le ..).trans (Nat.add_le_add (h xy.1) (h xy.2))
  omega

theorem mem_letters : v ∈ letters b n x ↔ ∃ i < n, digit b i x = v := by
  simp [letters]

theorem next_good :
    good b (n+1) S x ↔ good b n S x ∧ digit b n x ∈ S ∧ digit b n x ∉ letters b n x := by
  unfold good repeats
  rw [mem_letters]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨⟨fun i hi => a i (by omega),?_⟩,a n (by omega),?_⟩
    · rintro ⟨i,j,hij,hj,e⟩
      exact h ⟨i,j,hij,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      exact h ⟨i,n,hi,by omega,e⟩
  · rintro ⟨⟨a,h⟩,last,ne⟩
    constructor
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
      · exact a i e
      · exact last
    · rintro ⟨i,j,hij,hj,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact h ⟨i,j,hij,lt,e⟩
      · exact ne ⟨i,hij,e⟩

theorem next_apart :
    ¬meets b (n+1) x y ↔ ¬meets b n x y ∧ digit b n x ∉ letters b n y ∧
      digit b n y ∉ letters b n x ∧ digit b n y ≠ digit b n x := by
  rw [mem_letters,mem_letters]
  constructor
  · intro h
    refine ⟨?_,?_,?_,fun e => h ⟨n,by omega,n,by omega,e.symm⟩⟩
    · rintro ⟨i,hi,j,hj,e⟩
      exact h ⟨i,by omega,j,by omega,e⟩
    · rintro ⟨j,hj,e⟩
      exact h ⟨n,by omega,j,by omega,e.symm⟩
    · rintro ⟨i,hi,e⟩
      exact h ⟨i,by omega,n,by omega,e⟩
  · rintro ⟨h,a,c,d⟩ ⟨i,hi,j,hj,e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h ⟨i,hi',j,hj',e⟩
    · exact c ⟨i,hi',e⟩
    · exact a ⟨j,hj',e.symm⟩
    · exact d e.symm

theorem avoid (h : ¬hits b n F x) (hz : z ∈ F) : z ∉ letters b n x := by
  intro he
  obtain ⟨i,hi,e⟩ := mem_letters.mp he
  exact h ⟨i,hi,e.symm ▸ hz⟩

theorem remove_last (hs : z ∈ S) (hf : z ∈ F) :
    event b n z S F (x,y) ↔ digit b n x = z ∧ early b n S F (x,y) ∧
      digit b n y ∈ S \ blocked b n z (x,y) := by
  simp only [event,next_good,next_apart,early,clean,blocked,mem_sdiff,mem_insert,mem_union]
  apply and_congr_right
  intro he
  rw [he]
  constructor
  · rintro ⟨⟨gx,_,_⟩,⟨gy,sy,ny⟩,⟨h,_,nx,ne⟩,a,c⟩
    exact ⟨⟨gx,gy,a,c,h⟩,sy,not_or.mpr ⟨ne,not_or.mpr ⟨nx,ny⟩⟩⟩
  · rintro ⟨⟨gx,gy,a,c,h⟩,sy,q⟩
    obtain ⟨ne,q'⟩ := not_or.mp q
    obtain ⟨nx,ny⟩ := not_or.mp q'
    exact ⟨⟨gx,hs,avoid a hf⟩,⟨gy,sy,ny⟩,⟨h,avoid c hf,nx,ne⟩,a,c⟩

theorem stable (hx : x ≡ v [MOD b^n]) (hy : y ≡ w [MOD b^n]) :
    (early b n S F (x,y) ↔ early b n S F (v,w)) ∧
    blocked b n z (x,y) = blocked b n z (v,w) := by
  have e {a a' : ℕ} (ha : a ≡ a' [MOD b^n]) :
      (good b n S a ↔ good b n S a') ∧ (hits b n F a ↔ hits b n F a') ∧
      letters b n a = letters b n a' := by
    refine ⟨?_,?_,image_congr (fun i hi => earlier (mem_range.mp hi) ha)⟩
    · unfold good repeats
      have h1 : (∀ i < n, digit b i a ∈ S) ↔ ∀ i < n, digit b i a' ∈ S := by
        exact forall_congr' fun i => forall_congr' fun hi => by rw [earlier hi ha]
      rw [h1]
      apply and_congr_right
      intro _
      apply not_congr
      refine exists_congr fun i => exists_congr fun j =>
        and_congr_right fun hij => and_congr_right fun hj => ?_
      rw [earlier (hij.trans hj) ha,earlier hj ha]
    · unfold hits
      exact exists_congr fun i => and_congr_right fun hi => by rw [earlier hi ha]
  have m : meets b n x y ↔ meets b n v w := by
    unfold meets
    refine exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
      and_congr_right fun hj => ?_
    rw [earlier hi hx,earlier hj hy]
  simp only [early,clean,blocked,(e hx).1,(e hy).1,(e hx).2.1,(e hy).2.1,m,
    (e hx).2.2,(e hy).2.2,and_self]

end Lumen.Completions
