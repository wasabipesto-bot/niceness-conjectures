import PackingPair

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Completions
open Finset Lumen.Narrow
open scoped BigOperators Classical

variable {p R n A B k t z : ℕ} {S F : Finset ℕ}
variable {L U : ℕ}

def binDigits (p R : ℕ) (S : Finset ℕ) (s : ℕ) :=
  S.filter (fun d => d < p*R ∧ d%R = s)

structure Bins (p R : ℕ) (S : Finset ℕ) (L U : ℕ) : Prop where
  cap : L ≤ p
  sizes : ∀ s < R, L ≤ #(binDigits p R S s) ∧ #(binDigits p R S s) ≤ U

theorem in_bin (hr : 0 < R) (hc : R.Coprime p) {xy : ℕ × ℕ}
    (h : xy ∈ baseSet p R n A B z S F) :
    ∃ s < R, extra p R n B z S xy = binDigits p R S s \ blocked (p*R) n z xy := by
  have hy := (mem_product.mp (mem_filter.mp h).1).2
  obtain ⟨s,⟨hs,fit⟩,_⟩ := unique_offset hr hc (mem_filter.mp hy).1
  refine ⟨s,hs,?_⟩
  ext d
  simp only [extra,binDigits,mem_sdiff,mem_filter,completion hr hc hs fit]
  tauto

theorem per_prefix (hr : 0 < R) (hc : R.Coprime p) (hb : Bins p R S L U)
    {xy : ℕ × ℕ} (h : xy ∈ baseSet p R n A B z S F) :
    L ≤ #(extra p R n B z S xy) + (2*n+1) ∧ #(extra p R n B z S xy) ≤ U := by
  obtain ⟨s,hs,e⟩ := in_bin hr hc h
  rw [e]
  obtain ⟨hl,hu⟩ := hb.sizes s hs
  refine ⟨?_,(card_le_card sdiff_subset).trans hu⟩
  have := size (p*R) n z xy
  have := le_card_sdiff (blocked (p*R) n z xy) (binDigits p R S s)
  omega

theorem sandwich (n A B : ℕ) (hp : 0 < p) (hr : 0 < R) (hc : R.Coprime p)
    (hb : Bins p R S L U) (hz : z < p*R) (hs : z ∈ S) (hf : z ∈ F) :
    let G := baseSet p R n A B z S F
    let H := pairs p R n A B z S F
    #G*L ≤ #H + #G*(2*n+1) ∧ #H ≤ #G*U := by
  dsimp only
  rw [count_pairs p R n A B hp hr hz hs hf]
  let G := baseSet p R n A B z S F
  have h := fun xy (hxy : xy ∈ G) => per_prefix hr hc hb hxy
  constructor
  · have e := sum_le_sum (s := G) (fun xy hxy => (h xy hxy).1)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
    exact e
  · have e := sum_le_sum (s := G) (fun xy hxy => (h xy hxy).2)
    rw [sum_const,smul_eq_mul] at e
    exact e

theorem thin {a g p L e : ℕ} (h : a*p ≤ g*p + e) (hg : g ≤ a) (hl : L ≤ p) :
    a*L ≤ g*L + e := by
  have e₁ := Nat.mul_le_mul_right (p-L) hg
  rw [Nat.mul_sub,Nat.mul_sub] at e₁
  have := Nat.mul_le_mul_left a hl
  have := Nat.mul_le_mul_left g hl
  omega

/-- Bound the unnormalized number of full word pairs. The loss is
    charged to the full prefix classes, with no minimum on the
    cardinalities left after applying the two internal tests. -/
theorem full_hit (A B : ℕ) (hp : 0 < p) (hr : 0 < R) (hc : R.Coprime p)
    (hw : Windows p R n k t) (hb : Bins p R S L U)
    (hz : z < p*R) (hs : z ∈ S) (hf : z ∈ F) :
    let X := words p R n R (residue p R n A z)
    let Y := words p R n 1 B
    let a := #(X.filter (good (p*R) n S)) * #(Y.filter (good (p*R) n S))
    let H := pairs p R n A B z S F
    a*L ≤ #H + (n*n + 5*n*#F + (2*n+1))*#X*#Y ∧ #H ≤ a*U := by
  intro X Y a H
  have hx : Tests p (p*R) n 4 X := narrow_tests _ hp hr hc hw
  have hy : Tests p (p*R) n 1 Y := ordinary_tests _ _ hp hr hc
  obtain ⟨hg,he⟩ := product_loss hx hy F
    (filter_subset (good (p*R) n S) X) (filter_subset (good (p*R) n S) Y)
  let G := baseSet p R n A B z S F
  change #G ≤ a at hg
  change a*p ≤ #G*p + _ at he
  rw [show n*n*1+n*#F*(4+1) = n*n + 5*n*#F by ring] at he
  have em := thin he hg hb.cap
  obtain ⟨lo,hi⟩ := sandwich n A B hp hr hc hb hz hs hf
  refine ⟨?_,hi.trans (Nat.mul_le_mul_right U hg)⟩
  have sub : a ≤ #X * #Y := Nat.mul_le_mul (card_le_card (filter_subset ..))
    (card_le_card (filter_subset ..))
  have lost := Nat.mul_le_mul_right (2*n+1) (hg.trans sub)
  change #G*L ≤ #H + #G*(2*n+1) at lo
  calc
    a*L ≤ #G*L + (n*n + 5*n*#F)*#X*#Y := em
    _ ≤ #H + (#X*#Y)*(2*n+1) + (n*n + 5*n*#F)*#X*#Y :=
      Nat.add_le_add (lo.trans (Nat.add_le_add le_rfl lost)) le_rfl
    _ = _ := by ring

/-- Swap the slots at the level of complete reference words. -/
theorem other_slot (p R n A B z : ℕ) (S F : Finset ℕ) :
    #(((words p R (n+1) 1 A) ×ˢ (words p R (n+1) 1 B)).filter
      (fun xy => event (p*R) n z S F xy.swap)) = #(pairs p R n B A z S F) := by
  apply card_bij (fun xy _ => xy.swap)
  · intro xy h
    obtain ⟨h,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩,e⟩
  · intro xy _ uv _ e
    simpa using congrArg Prod.swap e
  · intro xy h
    obtain ⟨h,e⟩ := mem_filter.mp h
    exact ⟨xy.swap,mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩,by simpa using e⟩,by simp⟩

end Lumen.Completions
