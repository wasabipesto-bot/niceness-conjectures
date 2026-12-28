import Selected

/- Contributor: Lumen, model GPT-6
   Translated prefixes. Positions in the window are read from low to high. -/
namespace Lumen.Cube
open Niceness Lumen.Full Finset

def cap (p Q : ℕ) (E : Finset ℕ) : Prop :=
  ∀ c : ℕ, (E.filter fun d => d % Q = c).card ≤ p / 2

def word (b Q s A C h : ℕ) : List ℕ :=
  lowDigits b (A + Q^s*C*h) s

def start (b Q s η : ℕ) := (Q^s*η)^3 / b^(2*s)

def win (b Q s η h : ℕ) := word b Q s (start b Q s η) (3*η^2) h

/-- A lift in the upper half of the prefix residue gives an affine window.
    The quotient in start keeps the carry from all lower cube digits. -/
theorem window {p Q b s h x : ℕ} (hb : b = p*Q) (hs : rootLen b = 2*s)
    (hb' : 0 < b) (hx : ∃ t, x = p^s*h + p^(2*s)*t) (η : ℕ) :
    joinWindow b x (Q^s*η) = win b Q s η h := by
  obtain ⟨t, rfl⟩ := hx
  have alg (P R : ℕ) :
      ((P*h + P^2*t)*(P*R)+R*η)^3 =
      (R*η)^3 + (P*R)^2 * (R*(3*η^2)*h) +
      (P*R)^3 * (3*t*η^2 + 3*η*P*(h+P*t)^2 + P^3*(h+P*t)^3) := by ring
  have hc : ((p^s*h + p^(2*s)*t)*b^s+Q^s*η)^3 ≡
      (Q^s*η)^3 + b^(2*s)*(Q^s*(3*η^2)*h) [MOD b^(2*s+s)] := by
    rw [show 2*s+s = s*3 by omega, show 2*s = s*2 by omega, pow_mul, pow_mul,
        pow_mul, hb, mul_pow, alg]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  unfold joinWindow win word lowDigits
  simp only [hs, show 2*s / 2 = s by omega]
  apply List.map_congr_left
  intro i hi
  rw [dig_eq hc (Nat.add_lt_add_left (List.mem_range.mp hi) (2*s))]
  unfold dig start
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos hb' _)]

theorem step {p Q b s i : ℕ} (hb : b = p*Q) (hb' : 0 < b)
    (hi : i ≤ s) (A C h t : ℕ) :
    dig b (A + Q^s*C*(h+p^i*t)) i =
      ((A + Q^s*C*h)/b^i + Q^(s-i)*C*t) % b := by
  have e : Q^s*C*(p^i*t) = b^i*(Q^(s-i)*C*t) := by
    rw [hb, mul_pow]
    calc
      _ = p^i*(Q^(i+(s-i))*C*t) := by rw [Nat.add_sub_of_le hi]; ring
      _ = _ := by rw [pow_add]; ring
  unfold dig
  rw [mul_add, e, ← add_assoc, Nat.add_mul_div_left _ _ (pow_pos hb' _)]

/-- At least p - floor(p/2) extensions, for any carry and any permitted bin. -/
theorem children {p Q b s i A C h : ℕ} {E : Finset ℕ}
    (hb : b = p*Q) (hb' : 0 < b) (hi : i < s)
    (hQ : p.Coprime Q) (hC : p.Coprime C) (he : cap p Q E) :
    p - p/2 ≤ ((range p).filter fun t =>
      dig b (A + Q^s*C*(h+p^i*t)) i ∉ E).card := by
  let f := fun t => dig b (A + Q^s*C*(h+p^i*t)) i
  let a := (A + Q^s*C*h)/b^i
  have hf (t : ℕ) : f t = (a + Q^(s-i)*C*t) % b := step hb hb' hi.le _ _ _ _
  have hbQ : Q ∣ b := hb ▸ dvd_mul_left _ _
  have hbp : p ∣ b := hb ▸ dvd_mul_right _ _
  have ht : ((range p).filter fun t => f t ∈ E).card ≤ p/2 := by
    refine le_trans (card_le_card_of_injOn f ?_ ?_) (he (a % Q))
    · intro t h
      refine mem_filter.mpr ⟨(mem_filter.mp h).2, ?_⟩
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
  have hsum := card_filter_add_card_filter_not (s := range p) (fun t => f t ∈ E)
  rw [card_range] at hsum
  change p-p/2 ≤ ((range p).filter fun t => f t ∉ E).card
  omega

def rows (p Q b s A C : ℕ) (E : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (range (p^i)).filter fun h => ∀ j ∈ range i, dig b (A+Q^s*C*h) j ∉ E

theorem count {p Q b s : ℕ} {E : Finset ℕ} (hp : 0 < p) (hb : b = p*Q)
    (hb' : 0 < b) (hQ : p.Coprime Q) (A C : ℕ) (hC : p.Coprime C)
    (he : cap p Q E) (i : ℕ) (hi : i ≤ s) :
    (p-p/2)^i ≤ (rows p Q b s A C E i).card := by
  induction i with
  | zero => simp [rows]
  | succ i ih =>
    let S := rows p Q b s A C E
    have hcell (h : ℕ) (hh : h ∈ S i) :
        p-p/2 ≤ ((S (i+1)).filter fun u => u % p^i = h).card := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hh
      have hh' := mem_range.mp h1
      refine (children (h := h) (A := A) hb hb' hi hQ hC he).trans
        (card_le_card_of_injOn (fun t => h+p^i*t) ?_ ?_)
      · intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hle := Nat.mul_le_mul_left (p^i) (show t+1 ≤ p from mem_range.mp ht1)
          rw [pow_succ]
          rw [mul_add, mul_one] at hle
          change h + p^i*t < p^i*p
          omega
        · intro j hj
          have hj' := mem_range.mp hj
          rcases (show j < i ∨ j = i by omega) with hji|rfl
          · have e : A + Q^s*C*(h+p^i*t) ≡ A + Q^s*C*h [MOD b^i] := by
              have hd : b^i ∣ Q^s*C*(p^i*t) := by
                rw [hb, mul_pow]
                exact ⟨Q^(s-i)*C*t, by
                  calc
                    _ = p^i*(Q^(i+(s-i))*C*t) := by
                      rw [Nat.add_sub_of_le (by omega : i ≤ s)]; ring
                    _ = _ := by rw [pow_add]; ring⟩
              rw [mul_add, ← add_assoc]
              obtain ⟨u, hu⟩ := hd
              rw [hu]
              exact Nat.add_mul_mod_self_left _ _ _
            rw [dig_eq e hji]
            exact h2 j (mem_range.mpr hji)
          · exact ht2
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh']
      · intro t _ u _ htu
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp i) (Nat.add_left_cancel htu)
    calc
      (p-p/2)^(i+1) = (p-p/2)^i*(p-p/2) := pow_succ _ _
      _ ≤ (S i).card*(p-p/2) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ∑ _h ∈ S i, (p-p/2) := by simp
      _ ≤ ∑ h ∈ S i, ((S (i+1)).filter fun u => u % p^i = h).card :=
        sum_le_sum hcell
      _ ≤ (S (i+1)).card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le ..

theorem through_window {p Q b s η : ℕ} {E : Finset ℕ} (hp : 0 < p) (hb : b = p*Q)
    (hb' : 0 < b) (hQ : p.Coprime Q) (hC : p.Coprime (3*η^2))
    (he : cap p Q E) :
    (p-p/2)^s ≤ ((range (p^s)).filter fun h =>
      Disjoint E (win b Q s η h).toFinset).card := by
  refine (count hp hb hb' hQ (start b Q s η) _ hC he s le_rfl).trans (card_le_card ?_)
  intro h hh
  obtain ⟨hh1, hh2⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hh1, disjoint_left.mpr ?_⟩
  intro d hd hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact hh2 j (mem_range.mpr (List.mem_range.mp hj)) hd

end Lumen.Cube
