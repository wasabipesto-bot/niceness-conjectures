import Readout

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R m k : ℕ} [NeZero p] [NeZero R]

def shift (w : DigitWord p R m) (k a : ℕ) := w + offsetStep p R m k a

theorem value (w : DigitWord p R m) (k a : ℕ) :
    (shift w k a).val = (w.val + (p*R)^k * R^(m-k) * a) % (p*R)^m := by
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  rfl

theorem old (w : DigitWord p R m) (hk : k ≤ m) (a j : ℕ) (hj : j < k) :
    digit (shift w k a) j = digit w j := by
  apply Fin.ext
  change (shift w k a).val / (p*R)^j % (p*R) = w.val / (p*R)^j % (p*R)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, value,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
  have hd : (p*R)^(j+1) ∣ (p*R)^k * R^(m-k) * a :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem here (w : DigitWord p R m) (hk : k < m) (a : ℕ) :
    (digit (shift w k a) k).val = (w.val / (p*R)^k + R^(m-k)*a) % (p*R) := by
  change (shift w k a).val / (p*R)^k % (p*R) = _
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, value,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega)), pow_succ,
    Nat.mod_mul_right_div_self, mul_assoc ((p*R)^k),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (NeZero.pos (p*R)) : 0 < (p*R)^k)]

theorem same_bin (w : DigitWord p R m) (hk : k < m) (a : ℕ) :
    offset p R (digit (shift w k a) k) = offset p R (digit w k) := by
  apply Fin.ext
  change (digit (shift w k a) k).val % R = (w.val / (p*R)^k % (p*R)) % R
  rw [here w hk, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),
    Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _),
    add_zero, Nat.mod_mod]

theorem distinct (h : p.Coprime R) (w : DigitWord p R m) (hk : k < m) :
    Function.Injective (fun a : Fin p => digit (shift w k a.val) k) := by
  intro a b he
  have he' := congrArg Fin.val he
  dsimp only at he'
  rw [here w hk, here w hk] at he'
  have hv : R^(m-k)*a.val ≡ R^(m-k)*b.val [MOD p*R] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he'
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime (h.pow_right _)
    (hv.of_dvd (dvd_mul_right _ _))).eq_of_lt_of_lt a.isLt b.isLt

def binSet (p R : ℕ) [NeZero R] (c : Fin R) :=
  univ.filter (fun x : Letter p R => offset p R x = c)

omit [NeZero p] in
theorem size_bin (c : Fin R) : #(binSet p R c) = p := by
  have hR := NeZero.pos R
  let f := fun a : Fin p => (⟨c.val + R*a.val,
    by rw [mul_comm p R]; exact pack c.isLt a.isLt⟩ : Letter p R)
  have hi : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel
      (show c.val + R*a.val = c.val + R*b.val from congrArg Fin.val hab)))
  have he : binSet p R c = univ.image f := by
    ext x
    simp only [binSet, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      have hv := congrArg Fin.val hx
      have ha : x.val / R < p := (Nat.div_lt_iff_lt_mul hR).mpr x.isLt
      refine ⟨⟨_, ha⟩, Fin.ext ?_⟩
      change c.val + R*(x.val / R) = x.val
      rw [← hv]
      exact Nat.mod_add_div x.val R
    · rintro ⟨a,rfl⟩
      apply Fin.ext
      change (c.val + R*a.val) % R = c.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

theorem full_bin (h : p.Coprime R) (w : DigitWord p R m) (hk : k < m) :
    univ.image (fun a : Fin p => digit (shift w k a.val) k) = binSet p R (offset p R (digit w k)) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, same_bin w hk _⟩
  · rw [card_image_of_injective _ (distinct h w hk), size_bin, card_univ, Fintype.card_fin]

end Lumen.Law
end
