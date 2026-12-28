import Selected

/- Contributor: Lumen, model GPT-6
   Counting the marginal probability of each surviving terminal point.
   The schedule and the underlying finite grid are arbitrary. -/
namespace Lumen.Proposal
open Finset Lumen.Full Lumen.Selected
noncomputable section

variable {α β : Type*} [DecidableEq β]

structure Chain (α β : Type*) where
  grid : Finset α
  live : ℕ → Finset α
  code : ℕ → α → β
  nested : ∀ i, live (i+1) ⊆ live i
  refineCode : ∀ i x y, code (i+1) x = code (i+1) y → code i x = code i y

namespace Chain
variable (C : Chain α β)

def parent (i : ℕ) (x : α) := (C.live i).filter fun y => C.code i y = C.code i x
def nextPool (i : ℕ) (x : α) :=
  (C.live (i+1)).filter fun y => C.code i y = C.code i x

/-- Forward equation for drawing a new point in the allowed part
of the current cell. Empty cells carry no successful transition. -/
def law : ℕ → α → ℝ
  | 0, _ => 1 / C.grid.card
  | i+1, x => ∑ y ∈ C.parent i x, law i y / (C.nextPool i y).card

def ratio (i : ℕ) (x : α) : ℝ :=
  (C.parent i x).card / (C.nextPool i x).card

theorem same {i : ℕ} {x y : α} (h : C.code i x = C.code i y) :
    C.law i x = C.law i y := by
  cases i with
  | zero => rfl
  | succ i =>
    have he := C.refineCode i x y h
    rw [law, law, parent, parent, he]

theorem exact_mass (i : ℕ) (x : α) :
    C.law i x = 1 / (C.grid.card : ℝ) * ∏ j ∈ range i, C.ratio j x := by
  induction i with
  | zero => simp [law]
  | succ i ih =>
    have he : C.law (i+1) x =
        ∑ _y ∈ C.parent i x, C.law i x / (C.nextPool i x).card := by
      rw [law]
      refine sum_congr rfl ?_
      intro y hy
      have h := (mem_filter.mp hy).2
      rw [C.same h, nextPool, nextPool, h]
    rw [he, sum_const, nsmul_eq_mul, prod_range_succ, ih, ratio]
    ring

/-- A lower bound using only good endpoints, with a product upper
bound on the proposal fractions along their paths. -/
theorem lower (i : ℕ) (G : Finset α) (D : ℝ) (hG : G ⊆ C.live i)
    (h : ∀ x ∈ C.live i, x ∈ G → D ≤ ∏ j ∈ range i, C.ratio j x) :
    G.card * (1 / (C.grid.card : ℝ) * D) ≤ ∑ x ∈ G, C.law i x := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rw [C.exact_mass]
  exact mul_le_mul_of_nonneg_left (h x (hG hx) hx) (by positivity)

end Chain

section
variable {ι : Type*} [Fintype ι]

private theorem expand {γ : Type*} (S : Finset γ) (w : γ → ℝ)
    (c : ι → ℝ) (F : ι → γ → ℝ) (k : ℕ) :
    (∑ x ∈ S, w x * (∑ i, c i * F i x)^k) =
      ∑ p : Fin k → ι, (∏ j, c (p j)) * ∑ x ∈ S, w x * ∏ j, F (p j) x := by
  simp_rw [Fintype.sum_pow, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- Compare raw moments via joint inclusion bounds. The repeated
indices matter since a digit can occur in several triples. -/
theorem raw {γ δ : Type*} (S : Finset γ) (T : Finset δ)
    (w : γ → ℝ) (v : δ → ℝ) (c : ι → ℝ) (F : ι → γ → ℝ)
    (G : ι → δ → ℝ) (k : ℕ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ p : Fin k → ι, (∑ x ∈ S, w x * ∏ j, F (p j) x) ≤
      ∑ y ∈ T, v y * ∏ j, G (p j) y) :
    (∑ x ∈ S, w x * (∑ i, c i * F i x)^k) ≤
      ∑ y ∈ T, v y * (∑ i, c i * G i y)^k := by
  rw [expand, expand]
  exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (h p)
    (prod_induction _ (fun x : ℝ => 0 ≤ x) (fun _ _ => mul_nonneg) zero_le_one
      (fun _ _ => hc _)))

end

/-- Passing from certified left words to the actual pinned lists
only requires retaining the requested letters. -/
theorem common_markers {b s x : ℕ} {A Z : Finset ℕ}
    (h : (leftWord b x s).Nodup)
    (hZ : (leftWord b x s).toFinset ⊆ Z ∪ A)
    (ha : A ⊆ key b s x) :
    (common b x s).Nodup ∧ key b s x ⊆ Z ∪ A ∧ A ⊆ key b s x := by
  refine ⟨h.sublist (common_left b x s), ?_, ha⟩
  intro a ha'
  exact hZ (List.mem_toFinset.mpr
    ((common_left b x s).subset (List.mem_toFinset.mp ha')))

end
end Lumen.Proposal
