import FirstEstimate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UnitCount
open Finset Lumen.Bins Lumen.Law Lumen.Adjacent Lumen.Start
open Lumen.Tail (total)
open scoped BigOperators Classical

variable {p R s j k c y : ℕ} [NeZero p] [NeZero R]

omit [NeZero p] in
theorem all_bins (x : Path p R) (n : ℕ) :
    ∑ a, used x n a = n := by
  simpa only [used, count_part, zero_add] using
    Bins.total (offset p R) (part x 0 n)

theorem bin_bound (hm : p-1 ≤ k) (j : ℕ) :
    weight p k j ≤ (2:ℝ)^j := by
  unfold weight
  split
  next hj =>
    obtain ⟨hz, hb⟩ := falling (NeZero.pos p) hm hj
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hb
  next => positivity

theorem path_bound (x : Path p R) (s : ℕ) :
    mass x (2*s) ≤ (4:ℝ)^s := by
  unfold mass
  split
  · refine le_trans (b := ∏ a, (2:ℝ)^used x (2*s) a) ?_ ?_
    · apply Finset.prod_le_prod₀
      · intro a _
        unfold weight
        split <;> positivity
      · exact fun a _ => bin_bound (by unfold available; split <;> omega) _
    · rw [prod_pow_eq_pow_sum,all_bins,pow_mul]
      norm_num
  · positivity

def sample (p R s c : ℕ) [NeZero p] [NeZero R] (a : Fin (p^(s-1))) :=
  rootPath p R s 0 c (2+p*a.val)

def clean (p R s c : ℕ) [NeZero p] [NeZero R] :=
  univ.filter fun a => legal (sample p R s c a) (2*s)

/-- Paying the maximum weight for every legal root also covers legal but capped roots. -/
theorem clean_count (p R s : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ)
    (h : 5/8 ≤ Tail.total p R v 2 s) :
    5*p^(s-1) ≤ 8*(4^s * #(clean p R s (v s))) := by
  let X := sample p R s (v s)
  have hh : (5:ℝ)/8 ≤ 𝔼 a, mass (X a) (2*s) := by
    simpa only [Tail.total,Average.nu,sample,X,mul_one] using h
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,le_div_iff₀ (by exact_mod_cast (Nat.pow_pos (NeZero.pos p) : 0 < p^(s-1)))] at hh
  have H : (5:ℝ)/8 * ↑(p^(s-1)) ≤ ∑ _a ∈ clean p R s (v s), (4:ℝ)^s := by
    refine hh.trans ?_
    rw [clean,sum_filter]
    apply sum_le_sum
    intro a _
    by_cases hx : legal (X a) (2*s)
    · rw [ite_eq_left hx]
      exact path_bound _ _
    · simp only [mass,X,ite_eq_right (show ¬legal (sample p R s (v s) a) (2*s) from hx)]
      exact le_rfl
  rw [sum_const,nsmul_eq_mul] at H
  have he : (5:ℝ)*↑(p^(s-1)) ≤ 8*(4^s * ↑(#(clean p R s (v s)))) := by linarith only [H]
  exact_mod_cast he

end Lumen.UnitCount
end
