import UnitDepth

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UnitCount
open Finset Lumen.Bins Lumen.Law Lumen.Adjacent Lumen.Start
open Lumen.Tail (total)
open scoped BigOperators Classical

variable {p R s j k c y : ℕ} [NeZero p] [NeZero R]

open Real (exp log)

/-- A concrete cofactor family meeting the small-component requirement of (Y0). -/
theorem unbounded (B : ℕ) :
    ∃ p R : ℕ, p.Prime ∧ p.Coprime R ∧ B < p ∧ B < p*R ∧
      p^6 ≤ R ∧ R ≤ p^7 ∧ p^6 < p*R ∧
      let s := depth (p*R)
      5*p^(s-1) ≤ 8*(4^s * #(classes p R s)) ∧ ∃ η < p^s, good p R s η := by
  let T := exp (100 * Taylor.coeff 800 4)
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (max (B+1) ⌈T⌉₊)
  have hb' : B < p := le_trans (le_max_left _ _) hb
  have ht : T ≤ (p:ℝ) := (Nat.le_ceil T).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hb))
  have hk : Taylor.coeff 800 4 ≤ log p/100 := by
    have h := (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
      (show exp (100 * Taylor.coeff 800 4) ≤ (p:ℝ) from ht)
    linarith only [h]
  let R := p^6+1
  have hr : 0 < R := Nat.succ_pos _
  have : NeZero R := ⟨hr.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : p.Coprime R := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p (by decide : 6 ≠ 0))).mpr hd))
  have hl : p^6 ≤ R := Nat.le_succ _
  have hu : R ≤ p^7 := by
    have h := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos 6)
    rw [mul_one,← pow_succ] at h
    exact h
  have hR : R^2 ≤ p^15 := (Nat.pow_le_pow_left hu 2).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by decide))
  obtain ⟨hn,_,hw⟩ := y0 hp hc hR hk
  exact ⟨p,R,hp,hc,hb',hb'.trans_le (Nat.le_mul_of_pos_right _ hr),hl,hu,
    (original_range hp hc hl hu hk).1,hn,hw⟩

end Lumen.UnitCount
end
