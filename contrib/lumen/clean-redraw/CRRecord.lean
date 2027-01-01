import CRSigns
import CRAtom

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Redraw
open Real Finset Lumen.PolyTest Lumen.ProductTest Lumen.Saving Lumen.DigitCenter
open Lumen.Sampled Lumen.Parent Lumen.ShellEnergy
open scoped BigOperators Classical
variable {b i d n l m : ℕ} {N c γ R ξ : ℝ} {X Y : Type}
variable {D : Type} [Fintype D] [DecidableEq D]
open Lumen.Bins

def cost (b i : ℕ) (γ : ℝ) :=
  ((64+36*π^2)+(32+40*π+36*π^2)+√(16*π^2+1024*π+837))*(b:ℝ)^(-(γ*i/2))

theorem redraw (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (F : Finset D) (p : ℤ × ℤ → Fin n → D) (q : Idx → Fin l → D) :
    ‖delta b (splitIndex c i) (level b i c) N ξ p q (clean F)‖ ≤
      2^(n+l) * cost b i γ := by
  refine Redraw.transfer F (functional b (splitIndex c i) (level b i c) N ξ p q) (ε:=cost b i γ) ?_
  intro g f hg hf
  change ‖delta b (splitIndex c i) (level b i c) N ξ p q (fun x y => g x*f y)‖ ≤ _
  rw [atom (show 0 < b by omega) (split_gap hγ hgap hi).1]
  obtain ⟨hs,ht⟩ := decode_test b (splitIndex c i) q f hf
  refine Replacement.paired hb hc hγ hgap hi hid hdb hN ξ hs ht (U:=fun k => (g (p k) : ℂ)) ?_
  intro j _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hg _

theorem paired (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (F : Finset D) (p : ℤ × ℤ → Fin (2*(i-splitIndex c i)) → D)
    (q : Idx → Fin (2*splitIndex c i) → D) :
    ‖delta b (splitIndex c i) (level b i c) N ξ p q (clean F)‖ ≤
      4^i * cost b i γ := by
  have hm : splitIndex c i ≤ i := by
    have he : c ≤ 1 := by linarith only [hγ,(lt_min_iff.mp hgap).2]
    unfold splitIndex
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) he)
  have h := redraw hb hc hγ hgap hi hid hdb hN ξ F p q
  rw [show 2*(i-splitIndex c i)+2*splitIndex c i = 2*i by omega,
    pow_mul,show (2:ℝ)^2 = 4 by norm_num] at h
  exact h

end Lumen.Redraw
end
