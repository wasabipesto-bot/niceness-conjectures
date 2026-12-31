import PCSum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

theorem low_small (hP : 0 < P) (hL : 0 < L) (hd : 0 < D) (hq : D ≤ P*L)
    (h : Centered P L f) (hf : Small f) (T : ℕ) :
    low (P*L) D T f ≤ (8*π*T/P)^2 := by
  have hin : input (P*L) f ≤ 4 := by
    unfold input
    refine (div_le_iff₀ (by positivity)).mpr ?_
    calc
      _ ≤ ∑ _u ∈ nodes (P*L), (2:ℝ)^2 :=
        sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (hf _) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,size]; ring
  exact (low_energy hP hL hd hq h T).trans
    ((mul_le_mul_of_nonneg_left hin (sq_nonneg _)).trans_eq (by ring))

theorem individual (hP : 0 < P) (hL : 0 < L) (hd : 0 < D) (hq : D ≤ P*L)
    (h : Centered P L f) (hf : Small f) (k : ℤ × ℤ) :
    ‖coeff (P*L) D f k‖ ≤ 8*π*(height k:ℝ)/P := by
  have hh : 0 ≤ height k := (abs_nonneg _).trans (le_max_left _ _)
  let T := (height k).toNat
  have ht : (T:ℤ) = height k := Int.toNat_of_nonneg hh
  have hk : k ∈ box (T+1) := mem_box.mpr (by omega)
  rw [← ht,Int.cast_natCast]
  apply le_of_sq_le_sq _ (by positivity)
  exact (single_le_sum (f:=fun p => ‖coeff (P*L) D f p‖^2)
    (fun _ _ => sq_nonneg _) hk).trans (low_small hP hL hd hq h hf T)

theorem restricted (q D T : ℕ) (f : ℝ × ℝ → ℂ) (S : Finset (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (hw : ∀ k ∈ S, w k ≤ 1) :
    (∑ k ∈ S ∩ box (T+1), ‖coeff q D f k‖^2 * w k) ≤ low q D T f := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (inter_subset_right (s₁:=S) (s₂:=box (T+1))) (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun k hk => mul_le_of_le_one_right (sq_nonneg _) (hw k (mem_inter.mp hk).1)

def radius (b m : ℕ) := ⌊(b:ℝ)^((m:ℝ)/3)⌋₊

theorem radius_scale (hb : 2 ≤ b) (hm : 0 < m) :
    (8*π*(radius b m:ℝ)/((b^(m-1):ℕ):ℝ))^2 ≤
      64*π^2 * (b:ℝ)^(2-4*(m:ℝ)/3) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr : (radius b m:ℝ) ≤ (b:ℝ)^((m:ℝ)/3) := Nat.floor_le (by positivity)
  calc
    _ ≤ (8*π*((b:ℝ)^((m:ℝ)/3))/((b^(m-1):ℕ):ℝ))^2 := by gcongr
    _ = _ := by
      rw [Nat.cast_pow,← rpow_natCast (b:ℝ) (m-1),Nat.cast_sub hm,Nat.cast_one,
        mul_div_assoc,← rpow_sub hp,mul_pow,← rpow_mul_natCast hp.le]
      rw [show ((m:ℝ)/3-(m-1))*(↑(2:ℕ):ℝ) = 2-4*(m:ℝ)/3 by push_cast; ring]
      ring

theorem mem_radius (b m : ℕ) (k : ℤ × ℤ) :
    k ∈ box (radius b m+1) ↔ (height k:ℝ) ≤ (b:ℝ)^((m:ℝ)/3) := by
  have hh : 0 ≤ height k := (abs_nonneg _).trans (le_max_left _ _)
  have ht : ((height k).toNat:ℤ) = height k := Int.toNat_of_nonneg hh
  rw [mem_box,show height k < (↑(radius b m+1):ℤ) ↔ (height k).toNat ≤ radius b m by omega,
    radius,Nat.le_floor_iff (by positivity),← Int.cast_natCast,ht]

/-- C4.85's exact mesh, with a power saving over separate mode counting. -/
theorem digit_low (hb : 2 ≤ b) (hm : 0 < m) (hd : 0 < D)
    (h : Centered (b^(m-1)) ((2*D+1)*b) f) (hf : Small f) :
    low (Smoothing.meshSize b m D) D (radius b m) f ≤
      64*π^2 * (b:ℝ)^(2-4*(m:ℝ)/3) := by
  have hp : 0 < b := by omega
  have he : Smoothing.meshSize b m D = b^(m-1)*((2*D+1)*b) := by
    unfold Smoothing.meshSize
    rw [← mul_assoc,mul_comm (b^(m-1)),mul_assoc,← pow_succ,Nat.sub_add_cancel hm]
  have hq := (Smoothing.compatible hb m D).2
  rw [he] at hq ⊢
  exact (low_small (by positivity) (by positivity) hd (by omega) h hf _).trans (radius_scale hb hm)

theorem digit_weighted (hb : 2 ≤ b) (hm : 0 < m) (hd : 0 < D)
    (h : Centered (b^(m-1)) ((2*D+1)*b) f) (hf : Small f)
    (w : ℤ × ℤ → ℝ) (hw : ∀ k ∈ box (D+1), w k ≤ 1) :
    (∑ k ∈ (box (D+1)).filter (fun k => (height k:ℝ) ≤ (b:ℝ)^((m:ℝ)/3)),
      ‖coeff (Smoothing.meshSize b m D) D f k‖^2 * w k) ≤
      64*π^2 * (b:ℝ)^(2-4*(m:ℝ)/3) := by
  have he : (box (D+1)).filter (fun k => (height k:ℝ) ≤ (b:ℝ)^((m:ℝ)/3)) =
      box (D+1) ∩ box (radius b m+1) := by
    ext k
    rw [mem_filter,mem_inter,mem_radius]
  rw [he]
  exact (restricted _ _ _ _ _ w hw).trans (digit_low hb hm hd h hf)

end Lumen.Parent
end
