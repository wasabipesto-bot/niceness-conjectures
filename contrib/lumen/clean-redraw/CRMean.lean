import PRRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Redraw
open Real Finset Lumen.PolyTest Lumen.ProductTest Lumen.Saving Lumen.DigitCenter
open Lumen.Sampled Lumen.Parent Lumen.ShellEnergy
open scoped BigOperators Classical
variable {b i d n l m : ℕ} {N c γ R ξ : ℝ} {X Y : Type}

def delta (b m : ℕ) (R N ξ : ℝ) (p : ℤ × ℤ → X) (q : Idx → Y)
    (K : X → Y → ℝ) : ℂ :=
  empirical N ξ fun t =>
    let x := p (Shift.digits R t)
    let z := torus (curve R t)
    let u := address (b^(m-1)) z
    (K x (q (address (b^m) z)) : ℂ) -
      (∑ a ∈ nodes b, (K x (q (combine b u a)) : ℂ)) / (b:ℂ)^2

def functional (b m : ℕ) (R N ξ : ℝ) (p : ℤ × ℤ → X) (q : Idx → Y) :
    (X → Y → ℝ) →ₗ[ℝ] ℂ where
  toFun := delta b m R N ξ p q
  map_add' K L := by
    simp only [delta, empirical, Pi.add_apply, Complex.ofReal_add, sum_add_distrib, add_div]
    simp_rw [add_sub_add_comm, sum_add_distrib, add_div]
  map_smul' a K := by
    simp only [delta, empirical, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      RingHom.id_apply, Complex.real_smul]
    simp_rw [← mul_sum, mul_div_assoc, ← mul_sub, ← mul_sum, mul_div_assoc]

def decode (b m : ℕ) (q : Idx → Y) (f : Y → ℝ) (z : ℝ × ℝ) : ℂ :=
  f (q (address (b^m) z))

theorem decode_test (b m : ℕ) (q : Idx → Y) (f : Y → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    UnitTest (decode b m q f) ∧ Flat (b^m) (decode b m q f) := by
  constructor
  · intro z _
    rw [decode,Complex.norm_real,Real.norm_eq_abs]
    exact hf _
  · intro z w _ _ hx hy
    simp only [decode,address,hx,hy]

end Lumen.Redraw
end
