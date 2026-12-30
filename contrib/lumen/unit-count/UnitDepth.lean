import UnitClasses

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UnitCount
open Finset Lumen.Bins Lumen.Law Lumen.Adjacent Lumen.Start
open Lumen.Tail (total)
open scoped BigOperators Classical

variable {p R s j k c y : ℕ} [NeZero p] [NeZero R]

def depth (b : ℕ) := ((b+3)/5)/2

theorem floors {b : ℕ} (hb : 8 ≤ b) : 1 ≤ depth b ∧ 8*depth b ≤ b := by
  unfold depth
  omega

omit [NeZero R] in
theorem witness (h : 5*p^(s-1) ≤ 8*(4^s * #(classes p R s))) :
    ∃ η < p^s, good p R s η := by
  have hp := NeZero.pos p
  have hx : 0 < #(classes p R s) := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  obtain ⟨η,hη⟩ := card_pos.mp hx
  exact ⟨η,mem_range.mp (mem_filter.mp hη).1,(mem_filter.mp hη).2⟩

omit [NeZero p] [NeZero R] in
theorem written (h : 5*p^(s-1) ≤ 8*(4^s * #(classes p R s))) :
    (p:ℝ)^(s-1)/(2*9^s) ≤ ↑(#(classes p R s)) := by
  have hb : 4^s ≤ (9:ℕ)^s := Nat.pow_le_pow_left (by decide) _
  have hm := Nat.mul_le_mul_right (#(classes p R s)) hb
  have hn : p^(s-1) ≤ #(classes p R s)*(2*9^s) := by
    rw [mul_comm (#(classes p R s)),mul_assoc]
    omega
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hn

theorem y0 (hp : p.Prime) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hk : Taylor.coeff 800 4 ≤ Real.log p/100) :
    let s := depth (p*R)
    5*p^(s-1) ≤ 8*(4^s * #(classes p R s)) ∧
    (p:ℝ)^(s-1)/(2*9^s) ≤ ↑(#(classes p R s)) ∧
    ∃ η < p^s, good p R s η := by
  have ht : 8 ≤ p*R := (large (Start.threshold (by decide) hk)).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos R))
  obtain ⟨hs,hb⟩ := floors ht
  have H := fixed_count hp hc hR hk hs hb
  exact ⟨H,written H,witness H⟩

theorem original_range (hp : p.Prime) (hc : p.Coprime R)
    (hl : p^6 ≤ R) (hu : R ≤ p^7) (hk : Taylor.coeff 800 4 ≤ Real.log p/100) :
    let s := depth (p*R)
    p^6 < p*R ∧ (p:ℝ)^(s-1)/(2*9^s) ≤ ↑(#(classes p R s)) := by
  have hR : R^2 ≤ p^15 := by
    refine (Nat.pow_le_pow_left hu 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by decide)
  exact ⟨hl.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos R)),
    (y0 hp hc hR hk).2.1⟩

end Lumen.UnitCount
end
