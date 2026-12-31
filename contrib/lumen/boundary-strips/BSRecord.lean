import BSUnion

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Strips
open Finset Real Lumen.NearVertex Lumen.ShellEnergy Lumen.Saving Lumen.PolyTest
open Lumen.KL (wave unit_wave)
open Lumen.Fejer (Near hits moment)
open scoped BigOperators Classical
variable {s : Finset ℤ} {z : ℤ → ℝ × ℝ} {B L H i d b : ℕ} {N ξ ε δ Y c γ : ℝ}

def probability (R N ξ : ℝ) (B : ℕ) (δ : ℝ) : ℝ :=
  let s := window ξ N (1/2) (1/4)
  (#(boundary s (points R N ξ) B δ):ℝ) / #s

theorem probability_bound {R : ℝ}
    (h : (#(boundary (window ξ N (1/2) (1/4)) (points R N ξ) B δ):ℝ) ≤
      9*π^2 * #(window ξ N (1/2) (1/4)) / Y) (hy : 0 < Y) :
    probability R N ξ B δ ≤ 9*π^2 / Y := by
  unfold probability
  dsimp only
  by_cases hp : #(window ξ N (1/2) (1/4)) = 0
  · rw [hp,Nat.cast_zero,div_zero]
    positivity
  have hn : 0 < (#(window ξ N (1/2) (1/4)):ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact (div_le_iff₀ hn).mpr (h.trans_eq (by ring))

theorem by_scale {y : ℝ} (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hB : 0 < B) (hB' : B ≤ b^(splitIndex c i)) (hy : 4 ≤ y) (hy' : y ≤ γ*i)
    (hr : (B:ℝ)*δ ≤ 4/(b:ℝ)^y) :
    probability (level b i c) N ξ B δ ≤ 9*π^2 * (b:ℝ)^(-y) := by
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hp := zero_lt_one.trans_le hb1
  have ht : 16 ≤ (b:ℝ)^y := by
    simpa using (large_G (i:=1) (γ:=y) hb (by simpa using hy)).1
  have hf : (B:ℝ)*(b:ℝ)^y ≤ ↑(2*cutoff b i c γ : ℕ) := by
    have ha : (B:ℝ) ≤ (b:ℝ)^(splitIndex c i) := by exact_mod_cast hB'
    rw [cutoff_eq hb,Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul ha (rpow_le_rpow_of_exponent_le hb1 hy') (by positivity)
      (by positivity)).trans ((Nat.le_ceil _).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have he : (b:ℝ)^(-5*γ*i) ≤ 1/(b:ℝ)^y := by
    rw [one_div,← rpow_neg hp.le]
    apply rpow_le_rpow_of_exponent_le hb1
    linarith only [hy,hy']
  rw [rpow_neg hp.le,← div_eq_mul_inv]
  exact probability_bound (strips (record_modes hb hc hγ hgap hi hid hdb hN ξ)
    hB ht hf hr (by positivity) he) (by positivity)

theorem fine (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ) :
    probability (level b i c) N ξ (b^(splitIndex c i))
      ((b:ℝ)^(-(splitIndex c i:ℝ)-γ*i/2)) ≤ 9*π^2 * (b:ℝ)^(-(γ*i/2)) := by
  have hp : 0 < b := by omega
  have h := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  refine by_scale hb hc hγ hgap hi hid hdb hN ξ (by positivity) le_rfl
    (by linarith only [h]) (by linarith only [h]) ?_
  have hp' : 0 < (b:ℝ) := Nat.cast_pos.mpr hp
  rw [Nat.cast_pow,← rpow_natCast,← rpow_add hp',
    show (splitIndex c i:ℝ)+(-(splitIndex c i:ℝ)-γ*i/2) = -(γ*i/2) by ring,
    rpow_neg hp'.le,← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem coarse (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ) :
    probability (level b i c) N ξ 1 (4*(b:ℝ)^(-(γ*i))) ≤
      9*π^2 * (b:ℝ)^(-(γ*i)) := by
  have hp : 0 < b := by omega
  have h := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  refine by_scale hb hc hγ hgap hi hid hdb hN ξ (by decide) (Nat.one_le_iff_ne_zero.mpr
    (by positivity)) (by linarith only [h]) le_rfl ?_
  rw [Nat.cast_one,one_mul,rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

end Lumen.Strips
end
