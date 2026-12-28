import Selected
import Mathlib.Combinatorics.SetFamily.Shatter

/- Contributor: Lumen, model GPT-6
   The low mask is shattered first. On the second pass we set all
   unused coordinates of that first set to zero on the suffix side. -/

namespace Lumen.Markers
open Niceness Lumen.Full Lumen.Selected Finset

def small (U : Finset ℕ) (d : ℕ) :=
  (U.powerset.filter fun a => a.card < d).card

theorem extract {U : Finset ℕ} {d : ℕ} (F : Finset (Finset ℕ))
    (hU : ∀ a ∈ F, a ⊆ U) (hd : small U d < F.card) :
    ∃ M ⊆ U, d ≤ M.card ∧ F.Shatters M := by
  by_contra hc
  have hsub : F.shatterer ⊆ U.powerset.filter fun a => a.card < d := by
    intro a ha
    have h := mem_shatterer.mp ha
    obtain ⟨t, ht, hs⟩ := h.exists_superset
    have hu := hs.trans (hU t ht)
    exact mem_filter.mpr ⟨mem_powerset.mpr hu,
      Nat.lt_of_not_ge (fun he => hc ⟨a, hu, he, h⟩)⟩
  exact Nat.not_le.mpr hd ((card_le_card_shatterer _).trans (card_le_card hsub))

def tailSet (b s y : ℕ) := (low b y s).toFinset

def trace (b s : ℕ) (M : Finset ℕ) (x : ℕ) := M ∩ key b s x

/-- Conditions before choosing one row for each vector. -/
def compatible (b s : ℕ) (X Y U W M : Finset ℕ) : Prop :=
  Disjoint U W ∧
  (∀ x ∈ X, b^(s-1) ≤ x ∧ x < b^s ∧ (common b x s).Nodup ∧
    Disjoint (key b s x) W ∧ key b s x ∩ U ⊆ M) ∧
  (∀ y ∈ Y, y < b^s ∧ (low b y s).Nodup ∧ tailSet b s y ⊆ U) ∧
  (∀ x ∈ X, ∀ y ∈ Y, x*b^s+y ∈ A b ∧ (joinWindow b x y).toFinset ⊆ W)

theorem pair {b s x y : ℕ} {X Y U W M D a c : Finset ℕ}
    (hs : rootLen b / 2 = s) (hc : compatible b s X Y U W M)
    (hD : c ⊆ D) (hx : x ∈ X) (hy : y ∈ Y)
    (ha : D ∩ trace b s M x = a) (ht : M ∩ tailSet b s y = c) :
    JoinPasses b x y ↔ Disjoint a c := by
  obtain ⟨hu, hr, hl, hw⟩ := hc
  obtain ⟨_, _, hn, hd, hm⟩ := hr x hx
  obtain ⟨_, hn', he⟩ := hl y hy
  obtain ⟨hA, hW⟩ := hw x hx y hy
  constructor
  · intro hp
    have hf := hp.2.1
    rw [forced_exact hs] at hf
    have hsep := (List.nodup_append.mp hf).2.2
    rw [← ha, ← ht]
    apply disjoint_left.mpr
    intro d had hcd
    have he' : d ∈ low b y s := List.mem_toFinset.mp (mem_inter.mp hcd).2
    have hk : d ∈ common b x s :=
      List.mem_toFinset.mp (mem_inter.mp (mem_inter.mp had).2).2
    exact hsep d he' d hk rfl
  · intro h
    refine ⟨by rwa [hs], ?_, ?_⟩
    · rw [forced_exact hs]
      refine List.nodup_append.mpr ⟨hn', hn, ?_⟩
      intro d h1 e h2 heq
      subst e
      have hf : d ∈ tailSet b s y := List.mem_toFinset.mpr h1
      have hk : d ∈ key b s x := List.mem_toFinset.mpr h2
      have hmd := hm (mem_inter.mpr ⟨hk, he hf⟩)
      have hcd : d ∈ c := ht ▸ mem_inter.mpr ⟨hmd, hf⟩
      exact disjoint_left.mp h (ha ▸ mem_inter.mpr
        ⟨hD hcd, mem_inter.mpr ⟨hmd, hk⟩⟩) hcd
    · rw [forced_exact hs]
      intro d hf hj
      have hwd := hW (List.mem_toFinset.mpr hj)
      rcases List.mem_append.mp hf with hp|hp
      · exact disjoint_left.mp hu (he (List.mem_toFinset.mpr hp)) hwd
      · exact disjoint_left.mp hd (List.mem_toFinset.mpr hp) hwd

/-- A copy of the entire disjointness matrix on actual distinct valid lists. -/
def matrix (b : ℕ) (D : Finset ℕ) (f g : Finset ℕ → ℕ) : Prop :=
  Set.InjOn f D.powerset ∧ Set.InjOn g D.powerset ∧
  JoinInput b (D.powerset.image f).toList (D.powerset.image g).toList ∧
  ∀ a ⊆ D, ∀ c ⊆ D, JoinPasses b (f a) (g c) ↔ Disjoint a c

theorem choose_labels {S D : Finset ℕ} (F : ℕ → Finset ℕ)
    (h : ∀ a ⊆ D, ∃ x ∈ S, F x = a) :
    ∃ f : Finset ℕ → ℕ, Set.InjOn f D.powerset ∧
      ∀ a ⊆ D, f a ∈ S ∧ F (f a) = a := by
  classical
  have he : ∀ a : Finset ℕ, ∃ x, a ⊆ D → x ∈ S ∧ F x = a := by
    intro a
    by_cases ha : a ⊆ D
    · obtain ⟨x, hx, hfa⟩ := h a ha
      exact ⟨x, fun _ => ⟨hx, hfa⟩⟩
    · exact ⟨0, fun h' => False.elim (ha h')⟩
  choose f hf using he
  refine ⟨f, ?_, hf⟩
  intro a ha c hc heq
  exact (hf a (mem_powerset.mp ha)).2.symm.trans
    ((congrArg F heq).trans (hf c (mem_powerset.mp hc)).2)

theorem realize {b s d k : ℕ} {Y U W : Finset ℕ}
    (hs : rootLen b = 2*s) (hu : ∀ y ∈ Y, tailSet b s y ⊆ U)
    (hy : small U k < (Y.image (tailSet b s)).card)
    (hx : ∀ M ⊆ U, k ≤ M.card → ∃ X : Finset ℕ,
      compatible b s X Y U W M ∧ small M d < (X.image (trace b s M)).card) :
    ∃ D ⊆ U, d ≤ D.card ∧ ∃ f g, matrix b D f g := by
  obtain ⟨M, hM, hk, hsh⟩ := extract (Y.image (tailSet b s)) (by
    intro a ha
    obtain ⟨y, hy', rfl⟩ := mem_image.mp ha
    exact hu y hy') hy
  obtain ⟨X, hc, hsize⟩ := hx M hM hk
  obtain ⟨D, hD, hd, htr⟩ := extract (X.image (trace b s M)) (by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact inter_subset_left) hsize
  obtain ⟨f, hf, hfx⟩ := choose_labels (S := X) (D := D) (fun x => D ∩ trace b s M x) (by
    intro a ha
    obtain ⟨u, hu', he⟩ := htr ha
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx', he⟩)
  obtain ⟨g, hg, hgy⟩ := choose_labels (S := Y) (D := D) (fun y => M ∩ tailSet b s y) (by
    intro c hc'
    obtain ⟨u, hu', he⟩ := hsh (hc'.trans hD)
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hu'
    exact ⟨y, hy', he⟩)
  refine ⟨D, hD.trans hM, hd, f, g, hf, hg, ?_, ?_⟩
  · unfold JoinInput
    simp only [hs, show 2*s / 2 = s by omega, show 2*s - s = s by omega]
    refine ⟨nodup_toList _, nodup_toList _, ?_, ?_⟩
    · intro x hx'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_toList.mp hx')
      obtain ⟨hl, hh, _⟩ := hc.2.1 _ (hfx a (mem_powerset.mp ha)).1
      exact ⟨hl, hh⟩
    · intro y hy'
      obtain ⟨c, hc', rfl⟩ := mem_image.mp (mem_toList.mp hy')
      exact (hc.2.2.1 _ (hgy c (mem_powerset.mp hc')).1).1
  · intro a ha c hc'
    exact pair (by omega) hc hc' (hfx a ha).1 (hgy c hc').1
      (hfx a ha).2 (hgy c hc').2

/-- Keep at least half of the witnesses, each in a large class. -/
theorem popular {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    {K : ℕ} (hp : 0 < K) (hk : (S.image f).card ≤ K) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧
      ∀ x ∈ T, S.card < 2*K*(S.filter fun y => f y = f x).card := by
  classical
  let n := S.card / (2*K)
  let P := fun x => (S.filter fun y => f y = f x).card ≤ n
  have h : (S.filter P).card ≤ n * K := by
    refine (card_le_mul_card_image_of_maps_to (f := f) (t := S.image f)
      (fun a ha => mem_image_of_mem _ (mem_filter.mp ha).1) n ?_).trans
      (Nat.mul_le_mul_left n hk)
    intro b _
    by_cases h : ((S.filter P).filter fun a => f a = b).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨ha', rfl⟩ := mem_filter.mp ha
      exact (card_le_card (filter_subset_filter _ (filter_subset P S))).trans
        (mem_filter.mp ha').2
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  refine ⟨S.filter (fun x => ¬ P x), filter_subset _ _, ?_, ?_⟩
  · have h' : n * (2*K) ≤ S.card := Nat.div_mul_le_self _ _
    rw [show n * (2*K) = 2*(n*K) by ring] at h'
    have heq := card_filter_add_card_filter_not (s := S) P
    omega
  · intro x hx
    have hl := (mem_filter.mp hx).2
    unfold P n at hl
    rw [mul_comm (2*K)]
    exact Nat.lt_of_not_ge (fun he => hl ((Nat.le_div_iff_mul_le (by omega)).mpr he))

/-- With one draw independent of the input label, some pattern is rare. -/
theorem rejection {α : Type*} (S : Finset α) (D : Finset ℕ)
    (F : α → Finset ℕ) (hf : ∀ x ∈ S, F x ⊆ D) :
    ∃ a ⊆ D, (S.filter fun x => F x = a).card * 2^D.card ≤ S.card := by
  obtain ⟨a, ha, h⟩ := exists_min_image D.powerset
    (fun a => (S.filter fun x => F x = a).card) (powerset_nonempty _)
  refine ⟨a, mem_powerset.mp ha, ?_⟩
  rw [← card_powerset]
  exact mul_card_image_le_card_of_maps_to
    (fun x hx => mem_powerset.mpr (hf x hx)) _ h

end Lumen.Markers
