import Couple

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Energy Lumen.Bins Lumen.Law
open scoped BigOperators Classical

variable {p R r m k r' m' k' n c c' : ℕ} [NeZero p] [NeZero R]

def rootPath (p R r m c y : ℕ) [NeZero p] [NeZero R] :=
  path (low p R r m c y) (words p R r m c y)

omit [NeZero p] [NeZero R] in
theorem same_low (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k ≤ m) (hk' : k' ≤ m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y e : ℕ) :
    rep p R (r+m) c e y ≡ rep p R (r'+m') c' e y [MOD (p*R)^(r+k)] := by
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  refine ⟨((spec hi e y).of_dvd (pow_dvd_pow p (by omega))).trans
    ((spec hi' e y).of_dvd (pow_dvd_pow p (by omega))).symm, ?_⟩
  have h (i a : ℕ) (h : r+k ≤ i) : rep p R i a e y ≡ 0 [MOD R^(r+k)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  exact (h _ _ (by omega)).trans (h _ _ (by omega)).symm

omit [NeZero p] [NeZero R] in
theorem begin_at (r k m z : ℕ) (hk : k ≤ m) :
    exposed r k (z % (p*R)^r) (↑(z / (p*R)^r) : DigitWord p R m) =
      z % (p*R)^(r+k) := by
  unfold exposed
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk), pow_add]
  have h := Nat.mod_add_div (z % ((p*R)^r*(p*R)^k)) ((p*R)^r)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  exact h

omit [NeZero p] [NeZero R] in
theorem begin_related (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k ≤ m) (hk' : k' ≤ m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y e : ℕ) :
    let a := rep p R (r+m) c e y
    let b := rep p R (r'+m') c' e y
    Related r k (a % (p*R)^r) (↑(a / (p*R)^r) : DigitWord p R m)
      r' k' (b % (p*R)^r') (↑(b / (p*R)^r') : DigitWord p R m') := by
  dsimp only
  refine ⟨he, start _ _ (dvd_mul_right _ _), start _ _ (dvd_mul_right _ _), ?_⟩
  rw [begin_at _ _ _ _ hk, begin_at _ _ _ _ hk', ← he]
  exact same_low hc he hk hk' hi hi' y e

theorem root_agree (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k ≤ m) (hk' : k' ≤ m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ) :
    agree (rootPath p R r m c y) (rootPath p R r' m' c' y) (2*(r+k)) := by
  intro a ha
  apply Fin.ext
  unfold rootPath
  rw [read_digit y a (by omega), read_digit y a (by omega)]
  have h := same_low hc he hk hk' hi hi' y (if a%2 = 0 then 2 else 3)
  unfold Nat.ModEq at h
  rw [← digit_mod _ (by omega : a/2 < r+k), h, digit_mod _ (by omega)]

variable {M : Type} [AddCommMonoid M] [Module ℚ≥0 M]

theorem common (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n ≤ m) (hk' : k'+n ≤ m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ)
    (F : Path p R → M)
    (hf : ∀ d e, agree d e (2*(r+k+n)) → F d = F e) :
    roll (fun z => F (path (low p R r m c y) z)) n k (words p R r m c y) =
    roll (fun z => F (path (low p R r' m' c' y) z)) n k' (words p R r' m' c' y) := by
  have hl : k ≤ m := by omega
  have hl' : k' ≤ m' := by omega
  exact couple hc (begin_related hc he hl hl' hi hi' y 2)
    (begin_related hc he hl hl' hi hi' y 3)
    (root_agree hc he hl hl' hi hi' y) hk hk' _ _ (fun _ _ h => hf _ _ h)

end Lumen.Adjacent
end
