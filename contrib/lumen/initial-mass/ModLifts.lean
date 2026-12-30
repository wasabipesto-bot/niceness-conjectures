import RootPair

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent Lumen.Energy
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

def liftRoot (p l y t : ℕ) := y + p^l*t

theorem reduces (p l y t : ℕ) : liftRoot p l y t ≡ y [MOD p^l] :=
  Nat.add_mul_mod_self_left ..

theorem residue (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) (t : ℕ) :
    liftRoot p l y t ≡ 2 [MOD p] :=
  ((reduces p l y t).of_dvd (dvd_pow_self p (by omega))).trans hy

theorem slopes (hp : p.Prime) (h : 3 < p) :
    p.Coprime 2 ∧ p.Coprime 4 ∧ p.Coprime 12 ∧ p.Coprime 8 := by
  have h₂ : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₃ : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)
  have h₄ := h₂.mul_right h₂
  exact ⟨h₂, h₄, h₄.mul_right h₃, h₄.mul_right h₂⟩

theorem square (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) (t : ℕ) :
    (liftRoot p l y t)^2 ≡ y^2 + p^l*(4*t) [MOD p^(l+1)] := by
  have he : (liftRoot p l y t)^2 = y^2 + p^l*((y+liftRoot p l y t)*t) := by
    unfold liftRoot
    ring
  rw [he, pow_succ p l]
  exact (((hy.add (residue hl hy t)).mul_right t).mul_left' (p^l)).add_left _

theorem cube (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) (t : ℕ) :
    (liftRoot p l y t)^3 ≡ y^3 + p^l*(12*t) [MOD p^(l+1)] := by
  have he : (liftRoot p l y t)^3 =
      y^3 + p^l*((y^2+y*liftRoot p l y t+(liftRoot p l y t)^2)*t) := by
    unfold liftRoot
    ring
  have hz := residue hl hy t
  have hs := ((hy.pow 2).add (hy.mul hz)).add (hz.pow 2)
  rw [he, pow_succ p l]
  exact ((hs.mul_right t).mul_left' (p^l)).add_left _

theorem cancel (hp : p.Prime) (hc : p.Coprime c) {t u : Fin p}
    (he : m + p^l*(c*t.val) ≡ m + p^l*(c*u.val) [MOD p^(l+1)]) : t = u := by
  rw [pow_succ] at he
  have h := Nat.ModEq.mul_left_cancel' (pow_ne_zero l hp.ne_zero)
    (Nat.ModEq.add_left_cancel' m he)
  exact Fin.ext ((h.cancel_left_of_coprime hc).eq_of_lt_of_lt t.isLt u.isLt)

theorem cross (hp : p.Prime) (h : 3 < p) (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p])
    {t u : Fin p}
    (he : (liftRoot p l y t)^2 + (liftRoot p l y u)^3 ≡
      (liftRoot p l y u)^2 + (liftRoot p l y t)^3 [MOD p^(l+1)]) : t = u := by
  have H := ((square hl hy t).add (cube hl hy u)).symm.trans
    (he.trans ((square hl hy u).add (cube hl hy t)))
  have step (a b : ℕ) : y^2 + p^l*(4*a) + (y^3 + p^l*(12*b)) =
      (y^2+y^3+p^l*(4*(a+b))) + p^l*(8*b) := by ring
  rw [step, step u.val t.val, add_comm u.val t.val] at H
  exact cancel hp (slopes hp h).2.2.2 H.symm

end Lumen.Start
end
