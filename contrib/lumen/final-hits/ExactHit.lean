import Proposal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Hits
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]
open Lumen.Narrow (words residue mem_band place mem_shift counts ordinary)

/- Fix a whole letter, with an arbitrary condition on the first n digits. -/
omit [NeZero p] in
theorem exact_hit (n C : ℕ) (z : Letter p R) (P : ℕ → Prop) :
    #((words p R (n+1) 1 C).filter fun x =>
      P (x%(p*R)^n) ∧ Lumen.Narrow.digit (p*R) n x = z.val) =
    #((words p R n R (residue p R n C z.val)).filter P) := by
  let B := p*R
  let U := B^n
  have hu : 0 < U := Nat.pow_pos (Nat.zero_lt_of_lt z.isLt)
  have hr := NeZero.pos R
  symm
  apply card_bij (fun w _ => w + U*z.val)
  · intro w hw
    obtain ⟨h,q⟩ := mem_filter.mp hw
    obtain ⟨hw',e⟩ := mem_band.mp h
    rw [← pow_succ] at e
    have ⟨lt,md,dv⟩ := place (show w < U from hw') z.isLt
    refine mem_filter.mpr ⟨mem_band.mpr ⟨?_,?_⟩,?_,?_⟩
    · rw [pow_succ]
      exact lt
    · rw [mul_one]
      exact (mem_shift (by positivity : 0 < R^(n+1))).mp e
    · change P ((w+U*z.val)%U)
      rwa [md]
    · change (w+U*z.val)/U%(p*R) = z.val
      rw [dv,Nat.mod_eq_of_lt z.isLt]
  · intro w _ v _ e
    exact Nat.add_right_cancel e
  · intro v hv
    obtain ⟨h,q,dig⟩ := mem_filter.mp hv
    obtain ⟨lt,e⟩ := mem_band.mp h
    rw [mul_one] at e
    rw [pow_succ,mul_comm] at lt
    have hlt : v/U < B := (Nat.div_lt_iff_lt_mul hu).mpr lt
    change v/U%B = z.val at dig
    rw [Nat.mod_eq_of_lt hlt] at dig
    have reconstruct : v%U + U*z.val = v := by rw [← dig,Nat.mod_add_div]
    refine ⟨v%U,mem_filter.mpr ⟨mem_band.mpr ⟨Nat.mod_lt _ hu,?_⟩,q⟩,reconstruct⟩
    rw [← pow_succ]
    apply (mem_shift (by positivity : 0 < R^(n+1))).mpr
    change v%U + U*z.val ≡ C [MOD R^(n+1)]
    rwa [reconstruct]

def hit (n : ℕ) (z : Letter p R) (x : ℕ) : ℝ :=
  if Lumen.Narrow.digit (p*R) n x = z.val then 1 else 0

omit [NeZero p] [NeZero R] in
theorem hit_nonneg (n : ℕ) (z : Letter p R) (x : ℕ) : 0 ≤ hit n z x := by
  unfold hit
  split <;> simp

omit [NeZero p] in
theorem hit_mean (n C : ℕ) (z : Letter p R) :
    (𝔼 v ∈ words p R (n+1) 1 C, hit n z v) =
      (#(words p R n R (residue p R n C z.val)) : ℝ) / ↑(p^(n+1) : ℕ) := by
  have h := exact_hit n C z (fun _ => True)
  simp only [true_and,filter_true] at h
  unfold hit
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const,nsmul_eq_mul,mul_one,h,
    ordinary _ _ _ _ (NeZero.pos _)]

theorem hit_bound (C : ℕ) (z : Letter p R) (hw : R ≤ p^n) :
    (𝔼 v ∈ words p R (n+1) 1 C, hit n z v) ≤ 2 / (↑(p*R : ℕ) : ℝ) := by
  rw [hit_mean]
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := (counts p R n R (residue p R n C z.val) hr hr).1
  have he : #(words p R n R (residue p R n C z.val)) * (p*R) ≤ 2*p^(n+1) := by
    conv_lhs => rhs; rw [mul_comm p R]
    rw [← mul_assoc,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right p (by omega)
  exact_mod_cast he

end Lumen.Hits
end
