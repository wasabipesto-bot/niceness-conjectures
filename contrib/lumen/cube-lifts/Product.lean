import Pick

/- Contributor: Lumen, model GPT-6
   Finite implication on the original join. The two count inputs are
   the capped suffix set S and the uniform prefix lower count L. -/
namespace Lumen.Cube
open Niceness Lumen.Full Lumen.Selected Finset

def row (p b s h r : ℕ) (E W : Finset ℕ) (x : ℕ) : Prop :=
  (∃ t, x = p^s*h + p^(2*s)*t) ∧ b^s ≤ 2*x ∧ x < b^s ∧ x ≡ r [MOD b-1] ∧
  (leftWord b x s).Nodup ∧ Disjoint (leftWord b x s).toFinset E ∧
    Disjoint (leftWord b x s).toFinset W

def prefixCount (p Q b s L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ h < p^s, ∀ η ∈ S, ∃ r : ℕ, ∃ X : Finset ℕ,
    r+Q^s*η ≡ 0 [MOD b-1] ∧ L ≤ X.card ∧
    ∀ x ∈ X, row p b s h r (low b (Q^s*η) s).toFinset (win b Q s η h).toFinset x

theorem passes {p Q b s h r x η : ℕ} {E W : Finset ℕ} (hb : b = p*Q)
    (hb' : b = 10*s) (hs : 0 < s)
    (hx : row p b s h r E W x) (hc : admissible p Q b s η)
    (hr : r+Q^s*η ≡ 0 [MOD b-1]) (he : (low b (Q^s*η) s).toFinset = E)
    (hw : (win b Q s η h).toFinset = W) (hg : Disjoint E W) :
    JoinPasses b x (Q^s*η) ∧ (joinWindow b x (Q^s*η)).toFinset = W := by
  have hL : rootLen b = 2*s := by unfold rootLen; omega
  have hhalf : rootLen b / 2 = s := by omega
  obtain ⟨hx1, hx2, hx3, hx4, hn, hd, hw'⟩ := hx
  have hwin := window hb hL (by omega) hx1 η
  rw [← hwin] at hw
  refine ⟨⟨?_, ?_, ?_⟩, hw⟩
  · rw [hhalf]
    have hpos : 0 < Q := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hb; omega)
    have hy : Q^s*η < b^s := by
      rw [hb, mul_comm p, mul_pow]
      exact Nat.mul_lt_mul_of_pos_left hc.1 (pow_pos hpos _)
    exact band hb' hs hx2 hx3 hy ((hx4.add_right _).trans hr)
  · apply (forced_sub hhalf).nodup
    refine List.nodup_append.mpr ⟨hc.2.2.1, hn, ?_⟩
    intro d hd1 e he1 heq
    subst e
    exact disjoint_left.mp hd (List.mem_toFinset.mpr he1) (he ▸ List.mem_toFinset.mpr hd1)
  · rw [forced_exact hhalf]
    intro d hd1 hd2
    have hmem : d ∈ W := hw ▸ List.mem_toFinset.mpr hd2
    rcases List.mem_append.mp hd1 with h|h
    · exact disjoint_left.mp hg (he ▸ List.mem_toFinset.mpr h) hmem
    · exact disjoint_left.mp hw' (List.mem_toFinset.mpr ((common_left _ _ _).subset h)) hmem

/-- Selection of the entire product, including the common- and low-digit
    masks, both residue classes and the window set on the product. -/
theorem from_counts {p Q b s L : ℕ} (hp : 0 < p) (hb : b = p*Q)
    (hb' : b = 10*s) (hs : 0 < s) (hQ : p.Coprime Q)
    (S : Finset ℕ) (hn : S.Nonempty) (ha : ∀ η ∈ S, admissible p Q b s η)
    (hL : 0 < L) (hx : prefixCount p Q b s L S) :
    ∃ X Y K E W : Finset ℕ, ∃ r t : ℕ,
      X.Nonempty ∧ Y.Nonempty ∧ L ≤ 2^b*X.card ∧
      S.card*(p-p/2)^s ≤ p^s*(b*(2^b*2^b)*Y.card) ∧
      JoinInput b X.toList Y.toList ∧ r+t ≡ 0 [MOD b-1] ∧
      Disjoint K E ∧ Disjoint K W ∧ Disjoint E W ∧
      (∀ x ∈ X, key b s x = K ∧ x ≡ r [MOD b-1]) ∧
      (∀ y ∈ Y, (low b y s).toFinset = E ∧ y ≡ t [MOD b-1]) ∧
      (∀ x ∈ X, ∀ y ∈ Y, JoinPasses b x y ∧ (joinWindow b x y).toFinset = W) := by
  have hb1 : 1 < b := by omega
  have hpos : 0 < Q := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hb; omega)
  obtain ⟨h, hh, T, a, hat, hT, hsize, hcol⟩ := columns hp hb hb1 hQ S hn ha
  obtain ⟨r, U, hr, hu, hrow⟩ := hx h hh a (hT hat)
  obtain ⟨z, hz, hzsize⟩ := bucket U (key b s) (card_pos.mp (hL.trans_le hu))
  let X := U.filter fun x => key b s x = key b s z
  let Y := T.image (fun η => Q^s*η)
  have hzc : key b s z ⊆ (leftWord b z s).toFinset := fun _ hd =>
    List.mem_toFinset.mpr ((common_left b z s).subset (List.mem_toFinset.mp hd))
  have hgood := (hcol a hat).1
  have heq (η : ℕ) (hη : η ∈ T) :
      Q^s*η ≡ Q^s*a [MOD b-1] ∧
      (low b (Q^s*η) s).toFinset = (low b (Q^s*a) s).toFinset ∧
      (win b Q s η h).toFinset = (win b Q s a h).toFinset := by
    have e := (hcol η hη).2
    simpa only [label, Prod.mk.injEq, Nat.ModEq] using e
  refine ⟨X, Y, key b s z, (low b (Q^s*a) s).toFinset, (win b Q s a h).toFinset, r, Q^s*a,
    ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩, (show T.Nonempty from ⟨a, hat⟩).image _,
    hu.trans (hzsize.trans (Nat.mul_le_mul_right _ (keys hb1 U))), ?_, ?_, hr,
    Disjoint.mono_left hzc (hrow z hz).2.2.2.2.2.1,
    Disjoint.mono_left hzc (hrow z hz).2.2.2.2.2.2, hgood, ?_, ?_, ?_⟩
  · have hinj : Function.Injective fun η : ℕ => Q^s*η :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left (pow_pos hpos _) he
    unfold Y
    rw [card_image_of_injective _ hinj]
    exact hsize
  · unfold JoinInput
    have hlen : rootLen b = 2*s := by unfold rootLen; omega
    simp only [hlen, show 2*s / 2 = s by omega, show 2*s - s = s by omega]
    refine ⟨nodup_toList _, nodup_toList _, ?_, ?_⟩
    · intro x h1
      obtain ⟨_, hl, hu', _⟩ := hrow x (mem_filter.mp (mem_toList.mp h1)).1
      have h2 : b^(s-1)*2 ≤ b^s := by
        calc
          _ ≤ b^(s-1)*b := Nat.mul_le_mul_left _ hb1
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hs]
      exact ⟨by omega, hu'⟩
    · intro y h1
      obtain ⟨η, hη, rfl⟩ := mem_image.mp (mem_toList.mp h1)
      rw [hb, mul_comm p, mul_pow]
      exact Nat.mul_lt_mul_of_pos_left (ha η (hT hη)).1 (pow_pos hpos _)
  · intro x h1
    exact ⟨(mem_filter.mp h1).2, (hrow x (mem_filter.mp h1).1).2.2.2.1⟩
  · intro y h1
    obtain ⟨η, hη, rfl⟩ := mem_image.mp h1
    exact ⟨(heq η hη).2.1, (heq η hη).1⟩
  · intro x h1 y h2
    obtain ⟨η, hη, rfl⟩ := mem_image.mp h2
    obtain ⟨ht', he, hw⟩ := heq η hη
    exact passes hb hb' hs (hrow x (mem_filter.mp h1).1) (ha η (hT hη))
      ((ht'.add_left r).trans hr) he hw hgood

end Lumen.Cube
