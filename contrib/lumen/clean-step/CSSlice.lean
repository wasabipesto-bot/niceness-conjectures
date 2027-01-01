import CSClean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

variable [NeZero b]

def readPair (b n : ℕ) [NeZero b] (u : Idx) := digits b n u.1 u.2

def letters (b n : ℕ) [NeZero b] (u : Idx) := used (readPair b n u)

def slot (b : ℕ) (u : Idx) (j : ℕ) :=
  (if j%2 = 0 then u.1 else u.2) / b^(j/2) % b

theorem occurs {u : Idx} {a : ℕ} :
    a ∈ letters b n u ↔ ∃ j < 2*n, slot b u j = a := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨j,j.isLt,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,rfl⟩

omit [NeZero b] in
theorem lower_digit {j : ℕ} (hb : 0 < b) (hj : j < m) (v u : ℕ) :
    (v+b^m*u)/b^j%b = v/b^j%b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ m from hj)
  rw [hk,pow_add,pow_succ,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
    ← mul_assoc, mul_assoc b, Nat.add_mul_mod_self_left]

omit [NeZero b] in
theorem upper_digit (hb : 0 < b) (j : ℕ) {v : ℕ} (hv : v < b^m) (u : ℕ) :
    (v+b^m*u)/b^(m+j) = u/b^j := by
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hv,zero_add]

omit [NeZero b] in
theorem lo (hb : 0 < b) {j : ℕ} (hj : j < 2*m) (v u : Idx) :
    slot b (combine (b^m) u v) j = slot b v j := by
  simp only [slot,combine]
  split <;> exact lower_digit hb (by omega) _ _

omit [NeZero b] in
theorem high (hb : 0 < b) (j : ℕ) {v : Idx} (hv : v ∈ nodes (b^m)) (u : Idx) :
    slot b (combine (b^m) u v) (2*m+j) = slot b u j := by
  simp only [slot,combine,show (2*m+j)%2 = j%2 by omega,show (2*m+j)/2 = m+j/2 by omega]
  simp only [nodes,mem_product,mem_range] at hv
  split
  · rw [upper_digit hb _ hv.1]
  · rw [upper_digit hb _ hv.2]

theorem join (r : ℕ) (u : Idx) {v : Idx} (hv : v ∈ nodes (b^m)) :
    letters b (r+m) (combine (b^m) u v) = letters b r u ∪ letters b m v := by
  have hb := NeZero.pos b
  ext a
  rw [mem_union,occurs,occurs,occurs]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases he : j < 2*m
    · exact Or.inr ⟨j,he,(lo hb he _ _).symm⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      exact Or.inl ⟨k,by omega,(high hb k hv _).symm⟩
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨2*m+j,by omega,high hb j hv _⟩
    · exact ⟨j,by omega,lo hb hj _ _⟩

end Lumen.CleanStep
end
