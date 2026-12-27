import Join
import Mass
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/- Contributor: Lumen, model GPT-6
   Deterministic part of family G. The input uses the left endpoint for
   the numerical lower count. Selection tests only the common digits. -/

namespace Lumen.Selected
open Niceness Lumen.Full Finset

def common (b x s : ℕ) : List ℕ :=
  commonTop b ((x * b^s)^2) ((x * b^s + b^s - 1)^2) s ++
  commonTop b ((x * b^s)^3) ((x * b^s + b^s - 1)^3) s

def key (b s x : ℕ) : Finset ℕ := (common b x s).toFinset

theorem forced_exact {b s : ℕ} (hs : rootLen b / 2 = s) (x y : ℕ) :
    forcedDigits b x y = low b y s ++ common b x s := by
  have he : x*b^s+y ≡ y [MOD b^s] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  have hlo (k : ℕ) : lowDigits b ((x*b^s+y)^k) s = lowDigits b (y^k) s := by
    apply List.map_congr_left
    intro i hi
    exact dig_eq (he.pow k) (List.mem_range.mp hi)
  unfold forcedDigits
  simp only [hs, hlo, low, common, List.append_assoc]

theorem common_left (b x s : ℕ) :
    (common b x s).Sublist (leftWord b x s) :=
  (common_sub _ _ _ _).append (common_sub _ _ _ _)

private theorem full_length {b n d k : ℕ} (hb : 1 < b) (hk : k ≠ 0) (he : 2^k ≤ b)
    (h1 : b^d ≤ 2*n) (h2 : n < b^d) :
    len b (n^k) = d*k := by
  have hp : 0 < b^d := by positivity
  have hn : n ≠ 0 := by omega
  have h3 : b^(d*k) ≤ b*n^k := by
    rw [pow_mul]
    have h := Nat.pow_le_pow_left h1 k
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_right _ he)
  have h4 : n^k < b^(d*k) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left h2 hk
  have h5 := h3.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_base_pow_length_digits (m := n^k) hb) (by omega : 0 < b))
  rw [← pow_succ'] at h5
  have lo := (Nat.pow_lt_pow_iff_right hb).mp h5
  have hi := (Nat.base_pow_length_digits_le b (n^k) hb (pow_ne_zero _ hn)).trans_lt
    (Nat.mul_lt_mul_of_pos_left h4 (by omega : 0 < b))
  rw [← pow_succ'] at hi
  have hh := (Nat.pow_lt_pow_iff_right hb).mp hi
  unfold len
  omega

theorem band {b s x y : ℕ} (hb : b = 10*s) (hs : 0 < s)
    (hx : b^s ≤ 2*x) (hx' : x < b^s) (hy : y < b^s)
    (hr : x+y ≡ 0 [MOD b-1]) :
    x*b^s+y ∈ A b := by
  have h : 1 < b := by omega
  have h1 : b^(2*s) ≤ 2*(x*b^s+y) := by
    rw [two_mul, pow_add]
    linarith [Nat.mul_le_mul_right (b^s) hx]
  have h2 : x*b^s+y < b^(2*s) := by
    rw [two_mul, pow_add]
    linarith [Nat.mul_le_mul_right (b^s) (show x+1 ≤ b^s from hx')]
  have hlen : rootBound b 2 3 = 2*s := by unfold rootBound; omega
  have heq : b ≡ 1 [MOD b-1] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' h.le).mpr (dvd_refl _))
  have hn : x*b^s+y ≡ 0 [MOD b-1] := by
    have e := ((heq.pow s).mul_left x).add (Nat.ModEq.refl y)
    rw [one_pow, mul_one] at e
    exact e.trans hr
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hlen.symm ▸ h2), ?_⟩, ?_⟩
  · rw [full_length h (by decide : (2:ℕ) ≠ 0) (by norm_num; omega) h1 h2,
        full_length h (by decide : (3:ℕ) ≠ 0) (by norm_num; omega) h1 h2]
    omega
  · have e : b*(b-1)/2 = (b-1)*(5*s) := by
      rw [show b*(b-1) = (b-1)*(5*s)*2 by rw [hb]; ring]
      exact Nat.mul_div_cancel _ (by decide)
    unfold DigitSumOK
    rw [e]
    have hh := (hn.pow 2).add (hn.pow 3)
    norm_num at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm


theorem masked {P Q b s x y : ℕ} (hPQ : b = P*Q) (hb : b = 10*s) (hs : 0 < s)
    (hx : P^(2*s) ∣ x) (hy : Q^s ∣ y) (hl : b^s ≤ 2*x) (hu : x < b^s) (hyu : y < b^s)
    (hr : x+y ≡ 0 [MOD b-1]) (hn : (low b y s ++ leftWord b x s).Nodup)
    (he : ∀ d ∈ low b y s, d ∉ joinWindow b 0 y)
    (hd : Disjoint (key b s x) (joinWindow b 0 y).toFinset) : JoinPasses b x y := by
  have hL : rootLen b = 2*s := by unfold rootLen; omega
  have hs' : rootLen b / 2 = s := by omega
  refine ⟨by rw [hs']; exact band hb hs hl hu hyu hr,
    (forced_sub (x := x) (y := y) hs').nodup hn, ?_⟩
  rw [forced_exact hs', same_window hPQ hL hx hy]
  intro d h
  rcases List.mem_append.mp h with h|h
  · exact he d h
  · exact fun hw => disjoint_left.mp hd
      (show d ∈ key b s x from List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hw)

theorem keys {b s : ℕ} (hb : 1 < b) (X : Finset ℕ) :
    (X.image (key b s)).card ≤ 2^b := by
  suffices h : X.image (key b s) ⊆ (range b).powerset by
    simpa only [card_powerset, card_range] using card_le_card h
  intro K hK
  obtain ⟨x, _, rfl⟩ := mem_image.mp hK
  apply mem_powerset.mpr
  intro d hd
  apply mem_range.mpr
  have h := (common_left b x s).subset (List.mem_toFinset.mp hd)
  rcases List.mem_append.mp h with h|h <;>
    exact Nat.digits_lt_base hb (List.mem_reverse.mp (List.mem_of_mem_take h))

theorem select_key {L D : ℕ} (X Y : Finset ℕ) (g win : ℕ → Finset ℕ)
    (hX : 0 < X.card) (hY : 0 < Y.card) (hL : 0 < L) (hd : (X.image g).card ≤ D)
    (hc : ∀ y ∈ Y, L ≤ (X.filter fun x => Disjoint (g x) (win y)).card) :
    ∃ K ∈ X.image g, L ≤ 2*D*(X.filter fun x => g x = K).card ∧
      Y.card*L ≤ 2*X.card*(Y.filter fun y => Disjoint K (win y)).card := by
  let v := fun k : Finset ℕ => (Y.filter fun y => Disjoint k (win y)).card
  let w := fun k => (X.filter fun x => g x = k).card
  have hmap : ∀ i ∈ X, g i ∈ X.image g := fun _ hi => mem_image_of_mem _ hi
  have hw : (∑ k ∈ X.image g, w k) ≤ X.card := by
    unfold w
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le ..
  have hp : Y.card*L ≤ ∑ k ∈ X.image g, w k * v k := by
    calc
      Y.card*L = ∑ _y ∈ Y, L := by simp
      _ ≤ ∑ y ∈ Y, (X.filter fun x => Disjoint (g x) (win y)).card := sum_le_sum hc
      _ = ∑ x ∈ X, v (g x) := by unfold v; simp only [card_filter]; rw [sum_comm]
      _ = ∑ k ∈ X.image g, ∑ x ∈ X with g x = k, v (g x) :=
        (sum_fiberwise_of_maps_to hmap (fun x => v (g x))).symm
      _ = _ := by
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = ∑ x ∈ X with g x = k, v k :=
            sum_congr rfl fun _ hx => congrArg v (mem_filter.mp hx).2
          _ = _ := by simp [w]
  exact incidence (X.image g) w v D X.card L Y.card hX hL hY hd hw
    (fun _ _ => card_filter_le ..) hp

/-- The per-column count can use the larger list H. For the output,
    we only test the actual set of common digits against the window. -/
theorem rectangle {P Q b s L r t : ℕ} (X Y E : Finset ℕ)
    (hPQ : b = P*Q) (hb : b = 10*s) (hs : 0 < s) (hr : r+t ≡ 0 [MOD b-1])
    (hX : 0 < X.card) (hY : 0 < Y.card) (hL : 0 < L)
    (hx : ∀ x ∈ X, P^(2*s) ∣ x ∧ b^s ≤ 2*x ∧ x < b^s ∧ x ≡ r [MOD b-1] ∧
      (leftWord b x s).Nodup ∧ Disjoint (leftWord b x s).toFinset E)
    (hy : ∀ y ∈ Y, Q^s ∣ y ∧ y < b^s ∧ y ≡ t [MOD b-1] ∧
      (low b y s).Nodup ∧ (low b y s).toFinset = E ∧
      ∀ d ∈ low b y s, d ∉ joinWindow b 0 y)
    (hc : ∀ y ∈ Y, L ≤ (X.filter fun x =>
      Disjoint (leftWord b x s).toFinset (joinWindow b 0 y).toFinset).card) :
    ∃ K A B : Finset ℕ, A ⊆ X ∧ B ⊆ Y ∧ L ≤ 2*2^b*A.card ∧
      Y.card*L ≤ 2*X.card*B.card ∧ JoinInput b A.toList B.toList ∧
      (∀ x ∈ A, key b s x = K) ∧ (∀ x ∈ A, ∀ y ∈ B, JoinPasses b x y) := by
  let win := fun y => (joinWindow b 0 y).toFinset
  have hcount (y : ℕ) (h : y ∈ Y) :
      L ≤ (X.filter fun x => Disjoint (key b s x) (win y)).card := by
    refine (hc y h).trans (card_le_card ?_)
    intro x hxf
    obtain ⟨h1, h2⟩ := mem_filter.mp hxf
    refine mem_filter.mpr ⟨h1, Disjoint.mono_left ?_ h2⟩
    intro d hd
    exact List.mem_toFinset.mpr ((common_left b x s).subset (List.mem_toFinset.mp hd))
  obtain ⟨K, _, hA, hB⟩ := select_key X Y (key b s) win hX hY hL
    (keys (by omega : 1 < b) X) hcount
  refine ⟨K, _, _, filter_subset _ _, filter_subset _ _, hA, hB, ?_,
    fun _ h => (mem_filter.mp h).2, ?_⟩
  · unfold JoinInput
    have hL' : rootLen b = 2*s := by unfold rootLen; omega
    simp only [hL', show 2*s / 2 = s by omega, show 2*s - s = s by omega]
    refine ⟨nodup_toList _, nodup_toList _, ?_, ?_⟩
    · intro x h
      obtain ⟨_, hl, hu, _⟩ := hx x (mem_filter.mp (mem_toList.mp h)).1
      have e : b^(s-1)*2 ≤ b^s := by
        calc
          _ ≤ b^(s-1)*b := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hs]
      exact ⟨by omega, hu⟩
    · intro y h
      exact (hy y (mem_filter.mp (mem_toList.mp h)).1).2.1
  · intro x h1 y h2
    obtain ⟨hx', hk⟩ := mem_filter.mp h1
    obtain ⟨hy', hw⟩ := mem_filter.mp h2
    obtain ⟨hpx, hl, hu, hrx, hnx, hdx⟩ := hx x hx'
    obtain ⟨hqy, hyu, hry, hny, he, hw'⟩ := hy y hy'
    refine masked hPQ hb hs hpx hqy hl hu hyu ((hrx.add hry).trans hr) ?_ hw' (hk.symm ▸ hw)
    refine List.nodup_append.mpr ⟨hny, hnx, ?_⟩
    intro d hd d' hd' heq
    subst d'
    exact disjoint_left.mp hdx (List.mem_toFinset.mpr hd') (he ▸ List.mem_toFinset.mpr hd)

end Lumen.Selected
