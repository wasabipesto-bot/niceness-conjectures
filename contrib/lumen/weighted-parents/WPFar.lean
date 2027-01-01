import WPGram

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

structure Data (q A B h : ℝ) (n b L : ℕ) (w : ℕ → ℂ) : Prop where
  power : q = 3/2 ∨ q = 2/3
  base : 0 < b
  scale : 0 < B
  mode : 1 ≤ |h|
  length : 0 < L
  small : 32*|h| *(L:ℝ)^2 ≤ B
  lo : B/8 ≤ A
  hi : A + n ≤ B
  mask : ∀ r, ‖w r‖ ≤ 1

def entry (q A B h : ℝ) (b : ℕ) (w : ℕ → ℂ) (j r : ℕ) :=
  let m := (b:ℝ)*B
  w r * wave (h*m*((b*(A+j)+r)/m)^q)

variable (d : Data q A B h n b L w)
include d

theorem entry_le (j r : ℕ) : ‖entry q A B h b w j r‖ ≤ 1 := by
  simp only [entry,norm_mul,unit_wave,mul_one]
  exact d.mask r

theorem far (hs : s ≤ b) (hg : r+L ≤ s) (ht : s ≤ r+L^2) :
    ‖dot (entry q A B h b w) n r s‖ ≤ 5*B/L := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast d.length
  have hh : 0 < |h| := lt_of_lt_of_le zero_lt_one d.mode
  have he : (L:ℝ) ≤ (s:ℝ)-r := by
    rw [le_sub_iff_add_le']
    exact_mod_cast hg
  have hu : (s:ℝ)-r ≤ (L:ℝ)^2 := by
    rw [sub_le_iff_le_add']
    exact_mod_cast ht
  have sp : Span b B |h| r s A n :=
    ⟨by exact_mod_cast d.base,d.scale,hh,by positivity,by exact_mod_cast hs,
      sub_pos.mp (hL.trans_le he),
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans d.small,d.lo,d.hi⟩
  let m := (b:ℝ)*B
  let y := fun (j r : ℕ) => wave (h*m*((b*(A+j)+r)/m)^q)
  have ec : dot (entry q A B h b w) n r s = w s * conj (w r) * dot y n r s := by
    unfold dot
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [entry,map_mul,y,m]
    ring
  rw [ec,norm_mul,norm_mul,RCLike.norm_conj]
  have hd : (2:ℝ)*L ≤ π*(|h| *((s:ℝ)-r)) := by
    apply mul_le_mul two_le_pi _ hL.le pi_pos.le
    exact he.trans (le_mul_of_one_le_left (hL.le.trans he) d.mode)
  have hb := d.scale
  have hw : ‖w s‖ * ‖w r‖ ≤ 1 :=
    (mul_le_mul (d.mask _) (d.mask _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
  have ht' : ‖dot y n r s‖ ≤ 10*B/(π*(|h| *((s:ℝ)-r))) := pair sp d.power
  refine ht'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq ?_)
  field_simp
  ring

end Lumen.WeightedParents
end
