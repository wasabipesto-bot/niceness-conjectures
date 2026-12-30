import ModLifts

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent Lumen.Energy
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}

def atDepth (p R : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ) (i y : ℕ) :=
  rootPath p R i 0 (v i) y

def child (p R : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ) (l y : ℕ) (t : Fin p) :=
  atDepth p R v (l+1) (liftRoot p l y t)

def lowPart (p R : ℕ) (v : ℕ → ℕ) (l e y : ℕ) :=
  rep p R l (v l) e y % (p*R)^l

omit [NeZero p] [NeZero R] in
theorem low_lift (hc : p.Coprime R) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (l e y t : ℕ) :
    rep p R (l+1) (v (l+1)) e (liftRoot p l y t) % (p*R)^l =
      lowPart p R v l e y := by
  change rep p R (l+1) (v (l+1)) e (liftRoot p l y t) ≡
    rep p R l (v l) e y [MOD (p*R)^l]
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  have h := (spec (hv (l+1)) e (liftRoot p l y t)).of_dvd (pow_dvd_pow p (by omega : l ≤ l+1))
  have hz (i x : ℕ) (hi : l ≤ i) : rep p R i (v i) e x ≡ 0 [MOD R^l] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)
  exact ⟨(h.trans ((reduces p l y t).pow e)).trans (spec (hv l) e y).symm,
    (hz _ _ (by omega)).trans (hz _ _ le_rfl).symm⟩

theorem prefix_lift (hc : p.Coprime R) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (l y : ℕ) (t : Fin p) :
    agree (child p R v l y t) (atDepth p R v l y) (2*l) := by
  intro a ha
  apply Fin.ext
  unfold child atDepth rootPath
  rw [read_digit _ a (by omega),read_digit _ a (by omega)]
  simp only [Nat.add_zero]
  rw [← digit_mod _ (by omega : a/2 < l),low_lift hc hv]
  unfold lowPart
  rw [digit_mod _ (by omega)]

theorem new_digit (hc : p.Coprime R) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (l y : ℕ) (t : Fin p) (hj : j < 2) :
    (liftRoot p l y t)^(2+j) ≡ lowPart p R v l (2+j) y +
      (p*R)^l * (child p R v l y t (2*l+j)).val [MOD p^(l+1)] := by
  unfold child atDepth rootPath
  rw [read_digit _ _ (by omega)]
  have ha : (if (2*l+j)%2 = 0 then 2 else 3) = 2+j := by split <;> omega
  rw [Nat.add_zero,ha,show (2*l+j)/2 = l by omega,← low_lift hc hv l (2+j) y t.val]
  let z := rep p R (l+1) (v (l+1)) (2+j) (liftRoot p l y t)
  have he := Nat.mod_add_div (z % ((p*R)^l*(p*R))) ((p*R)^l)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,← pow_succ] at he
  rw [he]
  exact (spec (hv (l+1)) _ _).symm.trans
    ((Nat.mod_modEq z _).of_dvd (by rw [mul_pow]; exact dvd_mul_right _ _)).symm

end Lumen.Start
end
