import WPPeak

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

/-- Explicit power scale. Take D maximal with D^5 ≤ b for the best stated rate. -/
theorem power_scale {D : ℕ} (hq : q = 3/2 ∨ q = 2/3) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hh : 1 ≤ |h|) (hd : 32*|h| ≤ D) (hb : D^5 ≤ b)
    (hB : (b:ℝ) ≤ B) (ha : B/8 ≤ A) (hn : A+n ≤ B) :
    let P := fun j => peak (entry q A B h b w j) b
    (D:ℝ)^2 * ∑ j ∈ range n, (P j)^2 ≤ 64*B*b^2 ∧
      ∀ ε : ℝ, 0 < ε →
        (D:ℝ)^2 * (#((range n).filter (fun j => ε*b ≤ P j)):ℝ) * ε^2 ≤ 64*B := by
  have hpos : 0 < (D:ℝ) := by linarith only [hh,hd]
  have hp : 0 < D := by exact_mod_cast hpos
  have hp' : 0 < b := lt_of_lt_of_le (pow_pos hp 5) hb
  have hscale : 0 < B := lt_of_lt_of_le (by exact_mod_cast hp') hB
  have hsmall : 32*|h| * ((↑(D^2):ℝ)^2) ≤ B := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (D:ℝ)*((D:ℝ)^2)^2 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (D:ℝ)^5 := by ring
      _ ≤ (b:ℝ) := by exact_mod_cast hb
      _ ≤ B := hB
  have d : Data q A B h n b (D^2) w :=
    ⟨hq,hp',hscale,hh,pow_pos hp 2,hsmall,ha,hn,hw⟩
  have hs : (D^2)^5 ≤ b^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hb 2
  constructor
  · simpa only [Nat.cast_pow] using maximal d hs
  intro ε he
  simpa only [Nat.cast_pow] using exceptional d hs he

end Lumen.WeightedParents
end
