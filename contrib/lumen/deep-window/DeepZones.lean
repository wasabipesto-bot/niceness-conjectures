import DeepSweep

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep

variable {p Q s i δ η h : ℕ}

def W (p Q s δ η h : ℕ) := readout p Q s δ (zeta p Q s δ η h)

theorem zeta_unit (hs : 0 < s) (he : p.Coprime η) (Q δ h : ℕ) :
    p.Coprime (zeta p Q s δ η h) := by
  have hh : zeta p Q s δ η h ≡ η [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by simpa using pow_dvd_pow p hs) _) _)
  apply Nat.Coprime.symm
  unfold Nat.Coprime
  rw [hh.gcd_eq]
  exact he.symm

/-- The first m letters at the bottom need only m+s p-digits of h. -/
theorem bottom {m η' h' : ℕ} (co : p.Coprime Q) (hm : m ≤ s-3*δ)
    (ha : η' ≡ η [MOD p^(2*s+m)]) (hh : h' ≡ h [MOD p^(s+m)]) :
    W p Q s δ η' h' ≡ W p Q s δ η h [MOD (p*Q)^m] := by
  apply locality co
  · have ht := (hh.mul_left' (p^s)).mul_left (Q^δ)
    rw [← pow_add,show s+(s+m) = 2*s+m by omega, ← mul_assoc, ← mul_assoc,
        mul_comm (Q^δ) (p^s)] at ht
    exact ha.add ht
  · rw [Nat.sub_eq_zero_of_le hm,pow_zero]
    exact Nat.modEq_one

/-- D3. A child can have an arbitrary completion, including an arbitrary
    completion of the public shift above the digits it uses. -/
theorem suffix_sweep (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (he : p.Coprime η) (hi : i < s-3*δ)
    {e H : Fin p → ℕ}
    (ha : ∀ c, e c ≡ η + p^(2*s+i)*c.val [MOD p^(2*s+i+1)])
    (hh : ∀ c, H c ≡ h [MOD p^(s+i+1)]) :
    Sweep p Q i (W p Q s δ η h) (fun c => W p Q s δ (e c) (H c)) := by
  refine sweep hp hq co h3 (zeta_unit (by omega : 0 < s) he Q δ h)
    (Nat.coprime_one_right p) (by omega) ?_ ?_
  · intro c
    have ht := ((hh c).mul_left' (p^s)).mul_left (Q^δ)
    rw [← pow_add,show s+(s+i+1) = 2*s+i+1 by omega, ← mul_assoc, ← mul_assoc,
        mul_comm (Q^δ) (p^s)] at ht
    unfold zeta
    rw [one_mul,add_right_comm η]
    exact (ha c).add ht
  · intro c
    rw [Nat.sub_eq_zero_of_le hi,pow_zero]
    exact Nat.modEq_one

/-- D4. Only the currently exposed bin is prescribed, and the
    Q-coordinate of the shift stays fixed. -/
theorem shift_sweep (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (he : p.Coprime η) (hi : i < s)
    {H : Fin p → ℕ}
    (hh : ∀ c, H c ≡ h + p^(s+i)*c.val [MOD p^(s+i+1)])
    (hk : ∀ c, H c ≡ h [MOD Q^(2*δ)]) :
    Sweep p Q i (W p Q s δ η h) (fun c => W p Q s δ η (H c)) := by
  refine sweep hp hq co h3 (zeta_unit (by omega : 0 < s) he Q δ h)
    (co.pow_right δ) (by omega) ?_ ?_
  · intro c
    have ht := ((hh c).mul_left' (p^s)).mul_left (Q^δ)
    rw [← pow_add,show s+(s+i+1) = 2*s+i+1 by omega, ← mul_assoc, ← mul_assoc,
        mul_comm (Q^δ) (p^s)] at ht
    have hs : p^(2*s+i) = p^s * p^(s+i) := by rw [← pow_add,show 2*s+i=s+(s+i) by omega]
    unfold zeta
    refine (ht.add_left η).trans ?_
    rw [hs]
    unfold Nat.ModEq
    congr 1
    ring
  · intro c
    have ht := ((hk c).mul_left' (Q^δ)).mul_left (p^s)
    rw [← pow_add, ← mul_assoc, ← mul_assoc] at ht
    exact (ht.of_dvd (pow_dvd_pow _ (by omega))).add_left _

/-- Canonical CRT completions with unused higher p-digits free. -/
theorem shifts (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q) (hi : i < s)
    (δ h : ℕ) (tail : Fin p → ℕ) :
    ∃ H : Fin p → ℕ, (∀ c, H c < p^(2*s)*Q^(2*δ)) ∧
      (∀ c, H c ≡ h + p^(s+i)*c.val + p^(s+i+1)*tail c [MOD p^(2*s)]) ∧
      (∀ c, H c ≡ h + p^(s+i)*c.val [MOD p^(s+i+1)]) ∧
      (∀ c, H c ≡ h [MOD Q^(2*δ)]) := by
  let u (c : Fin p) := h + p^(s+i)*c.val + p^(s+i+1)*tail c
  have hc := (co.pow_left (2*s)).pow_right (2*δ)
  exact ⟨fun c => Nat.chineseRemainder hc (u c) h,
    fun c => Nat.chineseRemainder_lt_mul hc (u c) h (pow_pos hp _).ne' (pow_pos hq _).ne',
    fun c => (Nat.chineseRemainder hc (u c) h).property.1,
    fun c => ((Nat.chineseRemainder hc (u c) h).property.1.of_dvd
      (pow_dvd_pow _ (by omega))).trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)),
    fun c => (Nat.chineseRemainder hc (u c) h).property.2⟩

end Lumen.Deep
