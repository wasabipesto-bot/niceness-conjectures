import RelativeHit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

theorem extra_width (hw : Lumen.Narrow.Windows p R n l t) (hn : 1 ≤ n) :
    R*p ≤ p^n := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have hb : 0 < p*R := by positivity
  by_cases ht : t = 0
  · have h := hw.cross.trans (Nat.pow_le_pow_right hb (Nat.sub_le n l))
    rw [ht,Nat.sub_zero, mul_pow] at h
    have h1 : R ≤ 1 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^n*R^n by positivity)
      rw [one_mul]
      exact (show R*(p^n*R^n) = R^n*R*p^n by ring).trans_le h
    rw [show R = 1 by omega,one_mul]
    exact (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp hn)
  · have e := Nat.mul_le_mul_right (p*R) hw.top
    rw [← pow_succ (p*R)] at e
    have h := e.trans (Nat.pow_le_pow_right hb (show n-t+1 ≤ n by omega))
    rw [mul_pow] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < R^n by positivity)
    exact (show R*p*R^n ≤ R^n*R*(p*R) by
      calc
        _ = R^n*R*p := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right p hr)).trans h

def constant (n : ℕ) : ℝ :=
  (8*((3/2:ℝ)^(2*(n+1))-1)*↑(2*(n+1) : ℕ) + (4+↑(cost n n))) * (4/3)^(2*n+1)

theorem density_le (n p : ℕ) (hd : 0 ≤ D) :
    2*densityError n p D ≤
      (8*((3/2:ℝ)^(2*(n+1))-1)*↑(2*(n+1) : ℕ)) * (D+1/p) := by
  let a : ℝ := (3/2:ℝ)^(2*(n+1))-1
  let s : ℝ := ↑(2*(n+1) : ℕ)
  have hs : 1 ≤ s := by unfold s; exact_mod_cast (by omega : 1 ≤ 2*(n+1))
  have h₀ : 0 ≤ a := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  change 2*(4*a*(D+s/p)) ≤ 8*a*s*(D+1/p)
  have h : D + s/p ≤ s*(D+1/p) := by
    rw [mul_add, ← mul_div_assoc,mul_one]
    exact add_le_add (le_mul_of_one_le_left hd hs) le_rfl
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4*a by positivity)) (show (0:ℝ) ≤ 2 by norm_num)) (by exact le_of_eq (by ring))

theorem ref_le {f : ℕ} (hw : Lumen.Narrow.Windows p R n l t) (hn : 1 ≤ n)
    (hd : 0 ≤ D) (hf : f ≤ n) :
    refError p R n f D ≤ (4+↑(cost n n)) * (D+1/p) := by
  have hp := NeZero.pos p
  have h₁ : (R:ℝ)/p^n ≤ 1/p := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast extra_width hw hn
  have h₂ : cost n f ≤ cost n n :=
    Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hf)) le_rfl
  have e := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₂)
    (Nat.cast_nonneg (α := ℝ) p)
  unfold refError
  calc
    _ ≤ 1/(p:ℝ) + (3*D + (cost n n:ℝ)/p) := add_le_add h₁ (add_le_add le_rfl e)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,one_mul]
      nlinarith [show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity,
        show (0:ℝ) ≤ ↑(cost n n)*D by positivity]

/-- C4.36 §5.1 (5) at the specified slot, with earlier avoidance. -/
theorem estimate_five (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hw : Lumen.Narrow.Windows p R n l t)
    (h : Lumen.Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
    (ht : WordTests p R n (alphabet (path x w) (2*r+2*k)) u D)
    (second : Bool) (z : Letter p R) {F : Finset ℕ}
    (hz : fresh (path x w) (2*r+2*k) z) (hf : z.val ∈ F) (hsize : #F ≤ n) :
    |(p:ℝ)*R*u*probability x w k n second z F - 1| ≤ constant n * (D+1/p) := by
  have hd := Lumen.Fine.error_nonneg h
  have hn : 1 ≤ n := Nat.le_trans (card_pos.mpr (show F.Nonempty from ⟨_,hf⟩)) hsize
  have ha := with_rounding hc x w hk hw h ht second z hz hf
  have e := add_le_add (density_le n p hd) (ref_le hw hn hd hsize)
  rw [← add_mul] at e
  have hu : 0 < u := by linarith [h.lo]
  have hl : (1/u)^(2*n+1) ≤ (4/3:ℝ)^(2*n+1) := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hu]
    linarith [h.lo]
  have h₀ := (abs_nonneg _).trans ha
  have hs := (le_div_iff₀ (by positivity : 0 < u^(2*n+1))).mp h₀
  rw [zero_mul] at hs
  rw [div_eq_mul_inv,← inv_pow,← one_div] at ha
  refine ha.trans ((mul_le_mul e hl (by positivity) (hs.trans e)).trans_eq ?_)
  unfold constant
  rw [mul_right_comm]

end Lumen.Avoid
end
