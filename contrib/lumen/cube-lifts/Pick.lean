import LiftsGrid
import Mathlib.Data.Finset.Prod

/- Contributor: Lumen, model GPT-6
   One shift and a single triple of suffix labels. -/
namespace Lumen.Cube
open Niceness Lumen.Full Finset

theorem bucket {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (h : S.Nonempty) :
    ∃ a ∈ S, S.card ≤ (S.image f).card*(S.filter fun x => f x = f a).card := by
  obtain ⟨b, hb, he⟩ := exists_max_image (S.image f)
    (fun b => (S.filter fun x => f x = b).card) (h.image f)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  refine ⟨a, ha, ?_⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to (fun _ hx => mem_image_of_mem f hx) _ he

def admissible (p Q b s η : ℕ) : Prop :=
  η < p^s ∧ p.Coprime (3*η^2) ∧ (low b (Q^s*η) s).Nodup ∧
    cap p Q (low b (Q^s*η) s).toFinset

def good (b Q s η h : ℕ) : Prop :=
  Disjoint (low b (Q^s*η) s).toFinset (win b Q s η h).toFinset

instance (b Q s η h : ℕ) : Decidable (good b Q s η h) := by unfold good; infer_instance

def label (b Q s h η : ℕ) : ℕ × Finset ℕ × Finset ℕ :=
  (Q^s*η % (b-1), (low b (Q^s*η) s).toFinset, (win b Q s η h).toFinset)

theorem label_count {b : ℕ} (hb : 1 < b) (Q s h : ℕ) (S : Finset ℕ) :
    (S.image (label b Q s h)).card ≤ b*(2^b*2^b) := by
  have hsub : S.image (label b Q s h) ⊆
      (range b) ×ˢ ((range b).powerset ×ˢ (range b).powerset) := by
    have hlow (n : ℕ) (d : ℕ) (hd : d ∈ lowDigits b n s) : d ∈ range b := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
    intro a ha
    obtain ⟨η, _, rfl⟩ := mem_image.mp ha
    apply mem_product.mpr
    refine ⟨mem_range.mpr ((Nat.mod_lt _ (show 0 < b-1 by omega)).trans (by omega)),
      mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩⟩
    · intro d hd
      rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h <;> exact hlow _ _ h
    · intro d hd
      exact hlow _ _ (List.mem_toFinset.mp hd)
  simpa only [card_product, card_powerset, card_range] using card_le_card hsub

theorem columns {p Q b s : ℕ} (hp : 0 < p) (hb : b = p*Q) (hb' : 1 < b)
    (hQ : p.Coprime Q) (S : Finset ℕ) (hS : S.Nonempty)
    (hs : ∀ η ∈ S, admissible p Q b s η) :
    ∃ h < p^s, ∃ T : Finset ℕ, ∃ a ∈ T, T ⊆ S ∧
      S.card*(p-p/2)^s ≤ p^s*(b*(2^b*2^b)*T.card) ∧
      (∀ η ∈ T, good b Q s η h ∧ label b Q s h η = label b Q s h a) := by
  classical
  let R := range (p^s)
  let Y := fun h => S.filter fun η => good b Q s η h
  have hi : S.card*(p-p/2)^s ≤ ∑ h ∈ R, (Y h).card := by
    calc
      _ = ∑ _η ∈ S, (p-p/2)^s := by simp
      _ ≤ ∑ η ∈ S, (R.filter fun h => good b Q s η h).card := by
        refine sum_le_sum fun η he => ?_
        unfold good
        obtain ⟨_, hc, _, ht⟩ := hs η he
        exact through_window (s := s) hp hb (by omega) hQ hc ht
      _ = _ := by unfold Y; simp only [card_filter]; rw [sum_comm]
  obtain ⟨h, hh, hm⟩ := exists_max_image R (fun h => (Y h).card)
    (nonempty_range_iff.mpr (by positivity))
  have hmass : S.card*(p-p/2)^s ≤ p^s*(Y h).card := by
    apply hi.trans
    have ha := sum_le_sum hm
    simpa only [R, sum_const, smul_eq_mul, card_range] using ha
  have hn : (Y h).Nonempty := by
    have hp' := Nat.mul_pos (card_pos.mpr hS) (pow_pos (by omega : 0 < p-p/2) s)
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, card_empty, mul_zero] at hmass
    omega
  obtain ⟨a, ha, hsize⟩ := bucket (Y h) (label b Q s h) hn
  refine ⟨h, mem_range.mp hh, (Y h).filter (fun x => label b Q s h x = label b Q s h a), a, mem_filter.mpr ⟨ha, rfl⟩, ?_,
    hmass.trans (Nat.mul_le_mul_left _ (hsize.trans
      (Nat.mul_le_mul_right _ (label_count hb' Q s h (Y h))))), ?_⟩
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · intro η he
    exact ⟨(mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩

end Lumen.Cube
