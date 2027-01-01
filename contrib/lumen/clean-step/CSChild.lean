import CSSlice
import CSCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

variable [NeZero b]

theorem last_letters (a : Idx) (ha : a ∈ nodes b) :
    letters b 1 a = {a.1,a.2} := by
  simp only [nodes,mem_product,mem_range] at ha
  ext x
  rw [occurs,mem_insert,mem_singleton]
  have h0 : slot b a 0 = a.1 := by simp [slot,Nat.mod_eq_of_lt ha.1]
  have h1 : slot b a 1 = a.2 := by simp [slot,Nat.mod_eq_of_lt ha.2]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact Or.inl h0
    · exact Or.inr h1
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩

theorem extend (r m : ℕ) (u v a : Idx) (ha : a ∈ nodes b) :
    letters b r u ∪ letters b (m+1) (combine b v a) =
      insert a.1 (insert a.2 (letters b r u ∪ letters b m v)) := by
  have he := join m v (show a ∈ nodes (b^1) by simpa)
  rw [last_letters a ha,pow_one] at he
  rw [he]
  ext j
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem observed (Z : Finset ℕ) (r m : ℕ) (u : Idx) {v : Idx} (hv : v ∈ nodes (b^m)) :
    (Redraw.clean (forbidden b Z) (readPair b r u) (readPair b m v) : ℂ) =
      mark Z (2*(r+m)) (letters b (r+m) (combine (b^m) u v)) := by
  rw [joint,join r u hv,Nat.mul_add]
  rfl

theorem refreshed (hz : Z ⊆ range b) (r m : ℕ) (u : Idx) {v : Idx} (hv : v ∈ nodes (b^m)) :
    (∑ a ∈ nodes b, (Redraw.clean (forbidden b Z) (readPair b r u)
      (readPair b (m+1) (combine b v a)) : ℂ)) =
      (choices (#Z) (2*(r+m)) : ℂ) *
      mark Z (2*(r+m)) (letters b (r+m) (combine (b^m) u v)) := by
  have hs : #(letters b (r+m) (combine (b^m) u v)) ≤ 2*(r+m) := used_le (readPair b (r+m) (combine (b^m) u v))
  rw [← add_pair hz hs]
  refine sum_congr rfl fun a ha => ?_
  rw [joint,show 2*r+2*(m+1) = 2*(r+m)+2 by omega]
  change mark Z _ (letters b r u ∪ letters b (m+1) (combine b v a)) = mark Z _ _
  rw [extend r m u v a ha,join r u hv]

end Lumen.CleanStep
end
