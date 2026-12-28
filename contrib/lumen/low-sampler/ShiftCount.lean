import Witness

/- Contributor: Lumen, model GPT-6
   Two-sided count under simultaneous restrictions on any window positions. -/
namespace Lumen.Witness
open Niceness Lumen.Full Lumen.Cube Finset

def ceilingInBins (Q L : ℕ) (E : Finset ℕ) : Prop :=
  ∀ c, (E.filter fun d => d % Q = c).card ≤ L

-- Generalize the injection in C4.41, LiftsGrid.children, to either color.
theorem at_most {p Q b s i L : ℕ} {E : Finset ℕ} (hb : b = p*Q) (hb' : 0 < b)
    (hi : i < s) (hQ : p.Coprime Q) (A C h : ℕ) (hC : p.Coprime C)
    (he : ceilingInBins Q L E) :
    ((range p).filter fun t => dig b (A + Q^s*C*(h+p^i*t)) i ∈ E).card ≤ L := by
  let f := fun t => dig b (A + Q^s*C*(h+p^i*t)) i
  let a := (A + Q^s*C*h)/b^i
  have hf (t : ℕ) : f t = (a + Q^(s-i)*C*t) % b := step hb hb' hi.le _ _ _ _
  have hbQ : Q ∣ b := hb ▸ dvd_mul_left _ _
  have hbp : p ∣ b := hb ▸ dvd_mul_right _ _
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (he (a % Q))
  · intro t ht
    refine mem_filter.mpr ⟨(mem_filter.mp ht).2, ?_⟩
    rw [hf, Nat.mod_mod_of_dvd _ hbQ, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self Q (by omega : s-i ≠ 0)) C) t),
        add_zero, Nat.mod_mod]
  · intro t ht u hu e
    rw [hf, hf] at e
    have eq : a + Q^(s-i)*C*t ≡ a + Q^(s-i)*C*u [MOD b] := e
    have cop : p.Coprime (Q^(s-i)*C) := (hQ.pow_right _).mul_right hC
    have heq := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) (eq.of_dvd hbp))
    exact heq.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ht).1)
      (mem_range.mp (mem_filter.mp hu).1)

def allowed (p Q b s A C : ℕ) (I E : Finset ℕ) (i : ℕ) :=
  (range (p^i)).filter fun h => ∀ j ∈ range i, j ∈ I → dig b (A+Q^s*C*h) j ∈ E

theorem split_shifts {p Q b s i : ℕ} (hp : 0 < p) (hb : b = p*Q)
    (hi : i < s) (A C : ℕ) (I E : Finset ℕ) :
    (allowed p Q b s A C I E (i+1)).card =
    ∑ h ∈ allowed p Q b s A C I E i, ((range p).filter fun t =>
      i ∈ I → dig b (A+Q^s*C*(h+p^i*t)) i ∈ E).card := by
  let S := allowed p Q b s A C I E
  have pos := pow_pos hp i
  have lift (h t j : ℕ) (hj : j < i) :
      dig b (A+Q^s*C*(h+p^i*t)) j = dig b (A+Q^s*C*h) j := by
    apply dig_eq _ hj
    have hd : Q^s*C*(p^i*t) = b^i*(Q^(s-i)*C*t) := by
      rw [hb, mul_pow]
      calc
        _ = p^i*(Q^(i+(s-i))*C*t) := by rw [Nat.add_sub_of_le hi.le]; ring
        _ = _ := by rw [pow_add]; ring
    unfold Nat.ModEq
    rw [mul_add, hd, ← add_assoc, Nat.add_mul_mod_self_left]
  have prev (u : ℕ) (hu : u ∈ S (i+1)) : u % p^i ∈ S i := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos), ?_⟩
    intro j hj hjI
    rw [← lift _ (u/p^i) _ (mem_range.mp hj), Nat.mod_add_div]
    exact (mem_filter.mp hu).2 j (mem_range.mpr (by have := mem_range.mp hj; omega)) hjI
  have hsum := sum_card_fiberwise_eq_card_filter (s := S (i+1)) (t := S i) (fun u => u % p^i)
  rw [filter_true_of_mem prev] at hsum
  refine hsum.symm.trans (sum_congr rfl ?_)
  intro h hh
  have hh' := mem_range.mp (mem_filter.mp hh).1
  symm
  apply card_bij (fun t _ => h+p^i*t)
  · intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
    · have hle := Nat.mul_le_mul_left (p^i) (show t+1 ≤ p from mem_range.mp ht1)
      rw [pow_succ]
      rw [mul_add, mul_one] at hle
      omega
    · intro j hj hjI
      have hj' := mem_range.mp hj
      rcases (show j < i ∨ j = i by omega) with hji|rfl
      · rw [lift _ _ _ hji]
        exact (mem_filter.mp hh).2 j (mem_range.mpr hji) hjI
      · exact ht2 hjI
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh']
  · intro t _ u _ htu
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel htu)
  · intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    have he : h+p^i*(u/p^i) = u := by rw [← h2, Nat.mod_add_div]
    refine ⟨u/p^i, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, he⟩
    · rw [Nat.div_lt_iff_lt_mul pos, mul_comm, ← pow_succ]
      exact mem_range.mp (mem_filter.mp h1).1
    · rw [he]
      exact (mem_filter.mp h1).2 i (mem_range.mpr (by omega))


def pathBound (I : Finset ℕ) (p L n : ℕ) :=
  ∏ j ∈ range n, if j ∈ I then L else p

theorem both {p Q b s lo hi : ℕ} {E : Finset ℕ}
    (hp : 0 < p) (hb : b = p*Q) (hb' : 0 < b) (hQ : p.Coprime Q)
    (A C : ℕ) (hC : p.Coprime C) (I : Finset ℕ)
    (hl : ceilingInBins Q (p-lo) (range b \ E)) (hlp : lo ≤ p)
    (hu : ceilingInBins Q hi E) (i : ℕ) (his : i ≤ s) :
    pathBound I p lo i ≤ (allowed p Q b s A C I E i).card ∧
      (allowed p Q b s A C I E i).card ≤ pathBound I p hi i := by
  induction i with
  | zero => simp [allowed, pathBound]
  | succ i ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    let S := allowed p Q b s A C I E i
    let F := fun h => ((range p).filter fun t =>
      i ∈ I → dig b (A+Q^s*C*(h+p^i*t)) i ∈ E).card
    have cell (h : ℕ) :
        (if i ∈ I then lo else p) ≤ F h ∧ F h ≤ (if i ∈ I then hi else p) := by
      by_cases hI : i ∈ I
      · simp only [F, hI, ite_true, true_implies]
        refine ⟨?_, at_most hb hb' his hQ A C h hC hu⟩
        have low := at_most hb hb' his hQ A C h hC hl
        have hr (t : ℕ) : dig b (A+Q^s*C*(h+p^i*t)) i ∈ range b :=
          mem_range.mpr (Nat.mod_lt _ hb')
        simp only [mem_sdiff, hr, true_and] at low
        have hx := card_filter_add_card_filter_not (s := range p)
          (fun t => dig b (A+Q^s*C*(h+p^i*t)) i ∈ E)
        rw [card_range] at hx
        omega
      · simp [F, hI]
    rw [split_shifts hp hb his]
    simp only [pathBound, prod_range_succ] at *
    constructor
    · refine (Nat.mul_le_mul_right _ hlo).trans ?_
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum (s := S) (fun h _ => (cell h).1))
    · refine le_trans ?_ (Nat.mul_le_mul_right _ hhi)
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum (s := S) (fun h _ => (cell h).2))

theorem shifts {p Q b s η lo hi : ℕ} {E : Finset ℕ}
    (hp : 0 < p) (hb : b = p*Q) (hb' : 0 < b) (hQ : p.Coprime Q)
    (hC : p.Coprime (3*η^2)) (I : Finset ℕ)
    (hl : ceilingInBins Q (p-lo) (range b \ E)) (hlp : lo ≤ p)
    (hu : ceilingInBins Q hi E) :
    let K := ((range (p^s)).filter fun h => keep I (win b Q s η h) ⊆ E).card
    pathBound I p lo s ≤ K ∧ K ≤ pathBound I p hi s := by
  have bridge : ((range (p^s)).filter fun h => keep I (win b Q s η h) ⊆ E) =
      allowed p Q b s (start b Q s η) (3*η^2) I E s := by
    unfold allowed
    refine filter_congr fun h _ => ?_
    have hlen : (win b Q s η h).length = s := by simp [win, word, lowDigits]
    have get (j : ℕ) (hj : j < s) :
        (win b Q s η h)[j]?.getD 0 = dig b (start b Q s η + Q^s*(3*η^2)*h) j := by
      rw [List.getElem?_eq_getElem (by rwa [hlen])]
      simp [win, word, lowDigits]
    constructor
    · intro hsub j hj hjI
      rw [← get j (mem_range.mp hj)]
      exact hsub (mem_image.mpr ⟨j, mem_filter.mpr ⟨hjI, by rw [hlen]; exact mem_range.mp hj⟩, rfl⟩)
    · intro hd d hmem
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
      obtain ⟨hjI, hj'⟩ := mem_filter.mp hj
      rw [hlen] at hj'
      rw [get _ hj']
      exact hd _ (mem_range.mpr hj') hjI
  dsimp only
  rw [bridge]
  exact both hp hb hb' hQ _ _ hC I hl hlp hu s le_rfl

end Lumen.Witness
