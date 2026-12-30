import FSRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

def character (k : ℤ × ℤ) (z : ℝ × ℝ) : ℂ := wave (k.1*z.1+k.2*z.2)

def nodes (q : ℕ) := range q ×ˢ range q

def point (q : ℕ) (j : ℕ × ℕ) : ℝ × ℝ := ((j.1:ℝ)/q,(j.2:ℝ)/q)

theorem char_zero (z : ℝ × ℝ) : character (0,0) z = 1 := by
  simpa [character] using wave_int 0

theorem periodic (p : ℤ × ℤ) (z : ℝ × ℝ) (u v : ℤ) :
    character p (z.1+u,z.2+v) = character p z := by
  unfold character
  dsimp only
  rw [show (p.1:ℝ)*(z.1+u)+p.2*(z.2+v) = p.1*z.1+p.2*z.2 + ↑(p.1*u+p.2*v)
      by push_cast; ring, wave_add,wave_int,mul_one]

theorem block_zero {a : ℤ} (ha : a ≠ 0) (h : |a| < (q:ℤ)) :
    Fejer.block q ((a:ℝ)/q) = 0 := by
  have hh : |(a:ℝ)| < (q:ℝ) := by exact_mod_cast h
  have hq : 0 < (q:ℝ) := (abs_nonneg _).trans_lt hh
  have hx : |(a:ℝ)/q| < 1 := by
    rw [abs_div,abs_of_pos hq,div_lt_iff₀ hq,one_mul]
    exact hh
  have hu : |π*((a:ℝ)/q)| < π := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_lt_of_lt_one_right pi_pos hx
  have hs : sin (π*((a:ℝ)/q)) ≠ 0 :=
    mt (sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hu).1 (abs_lt.mp hu).2).mp
      (mul_ne_zero pi_pos.ne' (div_ne_zero (Int.cast_ne_zero.mpr ha) hq.ne'))
  have he := Fejer.chord_block q ((a:ℝ)/q)
  rw [mul_div_cancel₀ _ hq.ne',mul_comm π (a:ℝ),Real.sin_int_mul_pi,abs_zero] at he
  exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (abs_ne_zero.mpr hs))

theorem char_grid (p : ℤ × ℤ) (q : ℕ) :
    ∑ j ∈ nodes q, character p (point q j) =
      Fejer.block q ((p.1:ℝ)/q) * Fejer.block q ((p.2:ℝ)/q) := by
  rw [nodes,sum_product,Fejer.block,Fejer.block,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [character,← wave_add]
  unfold point
  dsimp only
  congr 1
  ring

theorem coords (hp : p ∈ box (L+1)) : |p.1| ≤ (L:ℤ) ∧ |p.2| ≤ (L:ℤ) := by
  rw [mem_box,height] at hp
  exact max_le_iff.mp (by omega : max |p.1| |p.2| ≤ (L:ℤ))

theorem ortho (hq : 2*L < q) (hp : p ∈ box (L+1)) (hk : k ∈ box (L+1)) :
    ∑ j ∈ nodes q, character p (point q j) * conj (character k (point q j)) =
      if p = k then (q:ℂ)^2 else 0 := by
  have he (z : ℝ × ℝ) :
      character p z * conj (character k z) = character (p.1-k.1,p.2-k.2) z := by
    rw [character,character,Fejer.cross,character]
    dsimp only
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [char_grid]
  by_cases hpk : p = k
  · subst k
    simp [Fejer.block,sq,show wave 0 = 1 by simpa using wave_int 0]
  rw [ite_eq_right hpk]
  obtain ⟨hp1,hp2⟩ := coords hp
  obtain ⟨hk1,hk2⟩ := coords hk
  have hh : 2*(L:ℤ) < q := by exact_mod_cast hq
  have h1 : |p.1-k.1| < (q:ℤ) := by linarith only [abs_sub p.1 k.1,hp1,hk1,hh]
  have h2 : |p.2-k.2| < (q:ℤ) := by linarith only [abs_sub p.2 k.2,hp2,hk2,hh]
  dsimp only
  by_cases h : p.1 = k.1
  · have hn : p.2 ≠ k.2 := fun e => hpk (Prod.ext h e)
    rw [block_zero (sub_ne_zero.mpr hn) h2,mul_zero]
  rw [block_zero (sub_ne_zero.mpr h) h1,zero_mul]

end Lumen.PolyTest
end
