import CRMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Redraw
open Real Finset Lumen.PolyTest Lumen.ProductTest Lumen.Saving Lumen.DigitCenter
open Lumen.Sampled Lumen.Parent Lumen.ShellEnergy
open scoped BigOperators Classical
variable {b i d n l m : ℕ} {N c γ R ξ : ℝ} {X Y : Type}

theorem corner (hb : 0 < b) (hm : 0 < m) (q : Idx → Y) (f : Y → ℝ) (u a : Idx) :
    child (b^(m-1)) b (decode b m q f) u a = (f (q (combine b u a)) : ℂ) := by
  rw [child,decode,show b^(m-1)*b = b^m by rw [← pow_succ,Nat.sub_add_cancel hm]]
  have h0 : (b:ℝ)^m ≠ 0 := by positivity
  simp only [address,point,Nat.cast_pow,mul_div_cancel₀ _ h0,Int.floor_natCast,Int.toNat_natCast]

theorem atom (hb : 0 < b) (hm : 0 < m) (R N ξ : ℝ) (p : ℤ × ℤ → X) (q : Idx → Y)
    (g : X → ℝ) (f : Y → ℝ) :
    delta b m R N ξ p q (fun x y => g x*f y) =
    empirical N ξ (fun t => (g (p (Shift.digits R t)) : ℂ) *
      differenceTest b m (decode b m q f) (torus (curve R t))) := by
  unfold delta
  apply congrArg (empirical N ξ)
  funext t
  simp only [differenceTest,DigitCenter.residual,in_torus,↓reduceIte,average,corner hb hm,
    Complex.ofReal_mul,← mul_sum,mul_div_assoc,mul_sub]
  rfl

end Lumen.Redraw
end
