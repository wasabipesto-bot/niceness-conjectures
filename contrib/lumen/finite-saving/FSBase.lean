import FSFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

def splitIndex (c : ℝ) (i : ℕ) := ⌊c*i⌋₊

def level (b i : ℕ) (c : ℝ) := (b:ℝ)^(i-splitIndex c i)

def cutoff (b i : ℕ) (c γ : ℝ) :=
  ⌈(b:ℝ)^((splitIndex c i:ℝ) + γ*i)⌉₊

def cells (b i : ℕ) (c γ : ℝ) :=
  ⌈(b:ℝ)^((splitIndex c i:ℝ) + 3*γ*i)/4⌉₊

theorem split_lower (hc : 0 ≤ c) (i : ℕ) : (splitIndex c i:ℝ) ≤ c*i :=
  Nat.floor_le (by positivity)

theorem split_upper (c : ℝ) (i : ℕ) : c*i < (splitIndex c i:ℝ)+1 :=
  Nat.lt_floor_add_one _

theorem split_le (hc : 0 ≤ c) (hc' : c ≤ 1) (i : ℕ) : splitIndex c i ≤ i := by
  have h : (splitIndex c i:ℝ) ≤ i :=
    (split_lower hc i).trans (mul_le_of_le_one_left (by positivity) hc')
  exact_mod_cast h

theorem cutoff_eq (hb : 2 ≤ b) (i : ℕ) (c γ : ℝ) :
    cutoff b i c γ = ⌈(b:ℝ)^(splitIndex c i)*(b:ℝ)^(γ*i)⌉₊ := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [cutoff,rpow_add hp,rpow_natCast]

theorem cells_eq (hb : 2 ≤ b) (i : ℕ) (c γ : ℝ) :
    cells b i c γ = ⌈(b:ℝ)^(splitIndex c i)*((b:ℝ)^(γ*i))^3/4⌉₊ := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [cells,rpow_add hp,rpow_natCast,← rpow_mul_natCast hp.le]
  rw [show γ*(i:ℝ)*(↑(3:ℕ):ℝ) = 3*γ*i by push_cast; ring]

theorem large_G (hb : 2 ≤ b) (hi : 4 ≤ γ*i) :
    16 ≤ (b:ℝ)^(γ*i) ∧ (b:ℝ)^3 ≤ (b:ℝ)^(γ*i) := by
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ b := by linarith only [h2]
  have hp : (b:ℝ)^4 ≤ (b:ℝ)^(γ*i) := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le h1
    simpa using hi
  exact ⟨le_trans (by norm_num : (16:ℝ) ≤ 2^4)
    ((pow_le_pow_left₀ (by norm_num) h2 4).trans hp),
    (pow_le_pow_right₀ h1 (by decide)).trans hp⟩

theorem large_level (hb : 2 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hgap : 36*γ ≤ 1-4*c) (i : ℕ) :
    ((b:ℝ)^(splitIndex c i))^3 * ((b:ℝ)^(γ*i))^36 ≤ level b i c := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : 0 < (b:ℝ) := zero_lt_one.trans_le h1
  rw [level,← rpow_natCast (b:ℝ) (splitIndex c i),← rpow_mul_natCast hp.le,
    ← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_natCast (b:ℝ) (i-splitIndex c i)]
  apply rpow_le_rpow_of_exponent_le h1
  rw [Nat.cast_sub (split_le hc hc' i)]
  push_cast
  linarith only [split_lower hc i,mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg i)]

theorem sample_size (hb : 2 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hγ : 0 ≤ γ) (hi : 4 ≤ γ*i) (hid : i ≤ d)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) : level b i c ≤ N := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  rw [level,← rpow_natCast,Nat.cast_sub (split_le hc hc' i)]
  refine le_trans (rpow_le_rpow_of_exponent_le h1 ?_) hN
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hid)
    (by linarith only [hc',hγ] : 0 ≤ 1-c+6*γ)
  linarith only [hl,hi,split_upper c i]

theorem cells_le (hb : 2 ≤ b) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hgap : 36*γ ≤ 1-4*c) (i : ℕ) : cells b i c γ ≤ b^i := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  rw [cells,Nat.ceil_le,Nat.cast_pow]
  refine le_trans (div_le_self (rpow_nonneg (by positivity) _) (by norm_num)) ?_
  rw [← rpow_natCast (b:ℝ) i]
  apply rpow_le_rpow_of_exponent_le h1
  have hx : c+3*γ ≤ 1 := by linarith only [hc,hγ,hgap]
  linarith only [split_lower hc i,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg i)]

end Lumen.Saving
end
