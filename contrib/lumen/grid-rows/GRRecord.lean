import GRRows

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint Lumen.Full Lumen.Cube Lumen.NearVertex
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

theorem alphabet (hb : b = 10*s) (he : #E ≤ 2*s) (hw : #W ≤ s) :
    7*s ≤ #(range b \ (E ∪ W)) := by
  have h := card_le_card_sdiff_add_card (s := range b) (t := E ∪ W)
  rw [card_range] at h
  have hu := card_union_le E W
  omega

/-- C4.41 §5, the exact passage from an event count to Input 2. -/
theorem input_two (hb : b = p*Q) (hb' : b = 10*s) (hs : 0 < s) (S : Finset ℕ)
    (hc : lowerCount b s L (density b p s)) :
    prefixCount p Q b s L S := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hb; omega)
  have hd : p ∣ b := hb.symm ▸ dvd_mul_right p Q
  intro h hh η _
  let E := (low b (Q^s*η) s).toFinset
  let W := (win b Q s η h).toFinset
  have he : #E ≤ 2*s := (List.toFinset_card_le _).trans (by
    simp [low,Niceness.lowDigits,two_mul])
  have hw : #W ≤ s := (List.toFinset_card_le _).trans (by
    simp [win,word,Niceness.lowDigits])
  let Z := range b \ (E ∪ W)
  have hZ : Z ⊆ range b := sdiff_subset
  have hz := alphabet hb' he hw
  have hn : Disjoint Z (E ∪ W) :=
    disjoint_left.mpr fun _ ha => (mem_sdiff.mp ha).2
  obtain ⟨r,_,hr⟩ := opposite (by omega : 1 < b) (Q^s*η)
  obtain ⟨X,hX,hall⟩ := rows (by omega) hp hd hh r hZ hz
    (Disjoint.mono_right subset_union_left hn) (Disjoint.mono_right subset_union_right hn) hc
  exact ⟨r,X,hr,hX,hall⟩

open Niceness Lumen.Selected

/-- Compose with C4.41's finite selection, retaining the exact two costs. -/
theorem rectangle (hb : b = p*Q)
    (hb' : b = 10*s) (hs : 0 < s) (hQ : p.Coprime Q)
    (S : Finset ℕ) (hn : S.Nonempty) (ha : ∀ η ∈ S, admissible p Q b s η)
    (hL : 0 < L) (hc : lowerCount b s L (density b p s)) :
    ∃ X Y K E W : Finset ℕ, ∃ r t : ℕ,
      X.Nonempty ∧ Y.Nonempty ∧ L ≤ 2^b*X.card ∧
      S.card*(p-p/2)^s ≤ p^s*(b*(2^b*2^b)*Y.card) ∧
      JoinInput b X.toList Y.toList ∧ r+t ≡ 0 [MOD b-1] ∧
      Disjoint K E ∧ Disjoint K W ∧ Disjoint E W ∧
      (∀ x ∈ X, key b s x = K ∧ x ≡ r [MOD b-1]) ∧
      (∀ y ∈ Y, (low b y s).toFinset = E ∧ y ≡ t [MOD b-1]) ∧
      (∀ x ∈ X, ∀ y ∈ Y, JoinPasses b x y ∧ (joinWindow b x y).toFinset = W) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hb; omega)
  exact from_counts hp hb hb' hs hQ S hn ha hL (input_two hb hb' hs S hc)

end Lumen.GridRows
end
