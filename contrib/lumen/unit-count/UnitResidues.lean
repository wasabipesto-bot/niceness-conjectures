import UnitWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UnitCount
open Finset Lumen.Bins Lumen.Law Lumen.Adjacent Lumen.Start
open Lumen.Tail (total)
open scoped BigOperators Classical

variable {p R s j k c y : ℕ} [NeZero p] [NeZero R]

/-- Interleave the low square and cube digits, retaining any padding zeros. -/
def letter (b z j : ℕ) :=
  z^(if j%2=0 then 2 else 3) / b^(j/2) % b

def good (p R s η : ℕ) :=
  p.Coprime η ∧ ∀ j < 2*s, letter (p*R) (R^s*η) j ≠ 0 ∧
    ∀ k < j, letter (p*R) (R^s*η) k ≠ letter (p*R) (R^s*η) j

def classes (p R s : ℕ) := (range (p^s)).filter (good p R s)

def eta (p s c : ℕ) (a : Fin (p^(s-1))) := c*(2+p*a.val) % p^s

omit [NeZero p] [NeZero R] in
theorem recover (hv : R^s*c ≡ 1 [MOD p^s]) (a : Fin (p^(s-1))) :
    R^s*eta p s c a ≡ 2+p*a.val [MOD p^s] := by
  refine ((Nat.mod_modEq _ _).mul_left (R^s)).trans ?_
  rw [← mul_assoc]
  simpa only [one_mul] using hv.mul_right (2+p*a.val)

omit [NeZero p] [NeZero R] in
theorem unit (hp : p.Prime) (h : 3 < p) (hs : 1 ≤ s)
    (hv : R^s*c ≡ 1 [MOD p^s]) (a : Fin (p^(s-1))) :
    p.Coprime (eta p s c a) := by
  have hr : 2+p*a.val ≡ 2 [MOD p] := Nat.add_mul_mod_self_left ..
  have ht := ((recover hv a).of_dvd (dvd_pow_self p (by omega))).trans hr
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
    ((ht.dvd_iff (dvd_refl p)).mp (dvd_mul_of_dvd_right hd _))

omit [NeZero R] in
theorem distinct (hs : 1 ≤ s) (hv : R^s*c ≡ 1 [MOD p^s]) :
    Function.Injective (eta p s c) := by
  intro a b he
  have ha := recover hv a
  rw [he] at ha
  have H := Nat.ModEq.add_left_cancel' 2 (ha.symm.trans (recover hv b))
  have hm : p^s = p*p^(s-1) := by
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel hs]
  rw [hm] at H
  exact Fin.ext ((Nat.ModEq.mul_left_cancel' (NeZero.ne p) H).eq_of_lt_of_lt a.isLt b.isLt)

omit [NeZero p] [NeZero R] in
theorem same_word (hc : p.Coprime R) (hv : R^s*c ≡ 1 [MOD p^s])
    (a : Fin (p^(s-1))) (he : 0 < k) :
    Energy.rep p R s c k (2+p*a.val) ≡ (R^s*eta p s c a)^k [MOD (p*R)^s] := by
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  refine ⟨(Energy.spec hv _ _).trans ((recover hv a).pow k).symm, ?_⟩
  have ha : Energy.rep p R s c k (2+p*a.val) ≡ 0 [MOD R^s] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact ha.trans (Nat.modEq_zero_iff_dvd.mpr
    ((dvd_mul_right (R^s) (eta p s c a)).trans (dvd_pow_self _ he.ne'))).symm

theorem actual (hc : p.Coprime R) (hv : R^s*c ≡ 1 [MOD p^s])
    (a : Fin (p^(s-1))) (hj : j < 2*s) :
    (sample p R s c a j).val = letter (p*R) (R^s*eta p s c a) j := by
  unfold sample rootPath letter
  rw [read_digit _ _ (by omega),Nat.add_zero]
  have he := same_word hc hv a (k := if j%2=0 then 2 else 3) (by split <;> decide)
  unfold Nat.ModEq at he
  rw [← digit_mod _ (by omega : j/2 < s),he,digit_mod _ (by omega)]

end Lumen.UnitCount
end
