import PCBessel

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

def slice (P L : ℕ) (f : ℝ × ℝ → ℂ) (j u : Idx) :=
  f (point (P*L) (combine L u j))

def diff (P L : ℕ) (k : ℤ × ℤ) (j : Idx) :=
  conj (character k (point (P*L) j) - 1)

theorem phase_split (hP : 0 < P) (hL : 0 < L) (k : ℤ × ℤ) (u j : Idx) :
    character k (point (P*L) (combine L u j)) =
      character k (point P u) * character k (point (P*L) j) := by
  rw [split_point hP hL,character,character,character,← wave_add]
  simp only [Prod.fst_add,Prod.snd_add]
  congr 1
  ring

theorem on_parent (hP : 0 < P) (hL : 0 < L) (h : Centered P L f)
    (u : Idx) (hu : u ∈ nodes P) (k : ℤ × ℤ) :
    (∑ j ∈ nodes L, slice P L f j u * conj (character k (point (P*L) (combine L u j)))) =
      ∑ j ∈ nodes L, (slice P L f j u * conj (character k (point P u))) * diff P L k j := by
  simp only [phase_split hP hL,map_mul,diff,map_sub,map_one,mul_sub,mul_one,mul_assoc]
  rw [sum_sub_distrib,← sum_mul,show (∑ j ∈ nodes L, slice P L f j u) = 0 from h u hu,
    zero_mul,sub_zero]

theorem decompose (hP : 0 < P) (hL : 0 < L) (h : Centered P L f) (k : ℤ × ℤ) :
    sampled (P*L) f k =
      (∑ j ∈ nodes L, hat P (slice P L f j) k * diff P L k j) / (L:ℂ)^2 := by
  rw [sampled,group P L hL,Nat.cast_mul,mul_pow,← div_div]
  congr 1
  have he := sum_congr (s₁:=nodes P) rfl (fun u hu => on_parent hP hL h u hu k)
  unfold slice at he
  rw [he,sum_comm,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,hat,div_eq_mul_inv]
  unfold slice
  ring

end Lumen.Parent
end
