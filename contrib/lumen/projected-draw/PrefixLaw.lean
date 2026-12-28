import Equation

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m k c : ℕ} [NeZero p] [NeZero R]

omit [NeZero p] [NeZero R] in
/-- The inverse for the lower depth can be taken from the original one. -/
theorem shorter (hk : k ≤ m) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) :
    R^(r+k)*(R^(m-k)*c) ≡ 1 [MOD p^(r+k)] := by
  rw [← mul_assoc, ← pow_add, show r+k+(m-k)=r+m by omega]
  exact hi.of_dvd (pow_dvd_pow _ (by omega))

omit [NeZero p] [NeZero R] in
theorem truncate (hc : p.Coprime R) (hk : k ≤ m)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (y e : ℕ) :
    rep p R (r+m) c e y ≡ rep p R (r+k) (R^(m-k)*c) e y [MOD (p*R)^(r+k)] := by
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  refine ⟨((spec hi e y).of_dvd (pow_dvd_pow p (by omega))).trans
    (spec (shorter hk hi) e y).symm, ?_⟩
  apply Nat.ModEq.trans (b := 0)
  · exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (pow_dvd_pow R (by omega : r+k ≤ r+m)) _)
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm

theorem digit_mod {b n j : ℕ} (a : ℕ) (h : j < n) :
    a % b^n / b^j % b = a / b^j % b := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega)), pow_succ, Nat.mod_mul_right_div_self]

theorem read_digit (y a : ℕ) (ha : a < 2*(r+m)) :
    (path (low p R r m c y) (words p R r m c y) a).val =
      rep p R (r+m) c (if a%2 = 0 then 2 else 3) y / (p*R)^(a/2) % (p*R) := by
  unfold path
  split
  next h =>
    simp only [low, digits]
    split <;> exact digit_mod _ (by omega)
  next h =>
    have h₁ : (a-2*r)%2 = a%2 := by omega
    have h₂ : (a-2*r)/2 < m := by omega
    simp only [digit, words, h₁]
    split <;> rw [ZMod.val_natCast, digit_mod _ h₂, Nat.div_div_eq_div_mul, ← pow_add,
      show r+(a-2*r)/2 = a/2 by omega]

theorem prefix_mass (hc : p.Coprime R) (hk : k ≤ m)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (y : ℕ) :
    mass (path (low p R r m c y) (words p R r m c y)) (2*r+2*k) =
      paired p R ∅ (low p R (r+k) 0 (R^(m-k)*c) y)
        (high p R 0 (words p R (r+k) 0 (R^(m-k)*c) y)) := by
  let d := path (low p R r m c y) (words p R r m c y)
  have hl : part d 0 (2*(r+k)) = low p R (r+k) 0 (R^(m-k)*c) y := by
    funext a
    apply Fin.ext
    change (d (0+a.val)).val = _
    unfold d
    rw [zero_add, read_digit y _ (by omega)]
    simp only [low, digits, Nat.add_zero]
    have hm (e : ℕ) := (show rep p R (r+m) c e y % (p*R)^(r+k) =
      rep p R (r+k) (R^(m-k)*c) e y % (p*R)^(r+k) from truncate hc hk hi y e)
    split <;> rw [← hm, digit_mod _ (by omega)]
  have hh : part d (2*(r+k)) (2*0) = high p R 0 (words p R (r+k) 0 (R^(m-k)*c) y) := by
    funext a
    exact Fin.elim0 a
  rw [show 2*r+2*k = 2*(r+k)+2*0 by omega, read_mass, hl, hh]

/-- The shorter root carries its own cutoff weight at depth r+k. -/
theorem lower_root (hc : p.Coprime R) (hk : k ≤ m)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (a₀ : ℕ) (F : Pay p R r m) :
    drawn p R r m k c a₀ F =
      𝔼 h : Fin (p^(r+k-1)),
        let y := a₀ + p*h.val
        let x := low p R r m c y
        let v := words p R r m c y
        let a := low p R (r+k) 0 (R^(m-k)*c) y
        let b := words p R (r+k) 0 (R^(m-k)*c) y
        (paired p R ∅ a (high p R 0 b) : ℂ) * draw x (F x) (m-k) k v := by
  unfold drawn
  apply expect_congr rfl
  intro h _
  dsimp only
  rw [prefix_mass hc hk hi]

end Lumen.Law
end
