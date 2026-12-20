import Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6. Moment transfer with one shared forbidden list. -/

open Finset Lumen.Transfer
namespace Lumen.Balanced

/-- In each part i there are n i draws, at most m i. The numbers a i
of forbidden labels are charged once across parts. -/
theorem total_hits {I : Type*} [Fintype I] (n m a : I → ℝ) (p : ℝ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≤ m i)
    (ha : ∀ i, 0 ≤ a i) (hp : ∑ i, a i ≤ p) :
    ∑ i, n i * (a i / m i) ≤ p := by
  apply le_trans _ hp
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc, div_le_iff₀ (hm i), mul_comm (a i)]
  exact mul_le_mul_of_nonneg_right (hn i) (ha i)

variable {W : Type*} [Fintype W] {b : ℕ}

open Classical in
/-- The linear combination may use any number of avoidance tests, each
with a singleton (or empty) support across positions. -/
theorem shared {I : Type*} [Fintype I]
    (Δ : ((W → Fin b) → ℝ) →ₗ[ℝ] ℝ)
    (ban : I → W → Finset (Fin b)) (support : I → Finset (Fin b))
    (hsub : ∀ i w, ban i w ⊆ support i) (hcard : ∀ i, (support i).card ≤ 1)
    (c : I → ℝ) (p : ℕ) (ε : ℝ)
    (h : ∀ S : Finset (Fin b), S.card ≤ p →
      ∀ A : W → Finset (Fin b), (∀ w, A w ⊆ S) → |Δ (avoid A)| ≤ ε) :
    |Δ (fun x => (∑ i, c i * avoid (ban i) x)^p)| ≤ (∑ i, |c i|)^p * ε := by
  apply moment Δ (fun i => avoid (ban i)) c p ε
  intro a
  let S := univ.biUnion fun j => support (a j)
  have hs : S.card ≤ p := by
    simpa [S] using card_biUnion_le_card_mul univ (fun j => support (a j))
      1 (fun j _ => hcard (a j))
  let A := fun w => univ.biUnion fun j => ban (a j) w
  have he : (fun x => ∏ j, avoid (ban (a j)) x) = avoid A := by
    funext x
    unfold avoid
    rw [prod_boole]
    simp only [A, mem_univ, forall_const, mem_biUnion, not_exists, not_and]
    simp only [show (∀ i w, x w ∉ ban (a i) w) ↔ (∀ w i, x w ∉ ban (a i) w) from forall_comm]
  rw [he]
  apply h S hs A
  intro w z hz
  obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨j, hj, hsub (a j) w hjz⟩

#print axioms total_hits
#print axioms shared
end Lumen.Balanced
