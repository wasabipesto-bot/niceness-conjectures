import UTLetters
import EPFactor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def event (b i : ℕ) (Z : Finset ℕ) (t : ℝ) : Prop :=
  Function.Injective (written b i t) ∧ ∀ j, ∃ a ∈ Z, (a:ℤ) = written b i t j

theorem event_iff [NeZero b] {t : ℝ} (ht : 0 ≤ t) :
    event b i Z t ↔ letters b i (full b i t) ⊆ Z ∧ #(letters b i (full b i t)) = 2*i := by
  let x := readPair b i (full b i t)
  have he (j : Fin (2*i)) : ((x j).val : ℤ) = written b i t j := read_eq ht j
  change _ ↔ used x ⊆ Z ∧ #(used x) = 2*i
  rw [used_full]
  constructor
  · rintro ⟨hin,hm⟩
    constructor
    · intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      obtain ⟨u,hu,hu'⟩ := hm j
      exact Nat.cast_injective (R:=ℤ) (hu'.trans (he j).symm) ▸ hu
    · intro j k h
      apply hin
      rw [← he,← he,h]
  · rintro ⟨hs,hi⟩
    constructor
    · intro j k h
      rw [← he,← he] at h
      exact hi (Fin.ext (Int.ofNat_inj.mp h))
    · intro j
      exact ⟨_,hs (mem_image.mpr ⟨j,mem_univ j,rfl⟩),he j⟩

theorem prob_eq [NeZero b] (hN : 0 < N) (i : ℕ) (Z : Finset ℕ) (ξ : ℝ) :
    prob b i Z N ξ = chance N ξ (event b i Z) := by
  unfold prob chance
  dsimp only
  rw [← sum_boole]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have ht := (by norm_num : (0:ℝ) ≤ 1/2).trans ((mem_window hN).mp hj).1
  simp only [passAt,event_iff ht]

end Lumen.UniformTransfer
end
