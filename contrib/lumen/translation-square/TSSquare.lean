import TSPhase

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translate
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.KL (wave wave_add unit_wave)
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {β t N ξ c γ : ℝ} {a : ℤ × ℤ → ℂ}

abbrev Freq := ℤ × ℤ

def pairs (D : ℕ) := box (D+1) ×ˢ box (D+1)
def gap (p : Freq × Freq) : Freq := p.1 - p.2

def squareCoeff (D : ℕ) (a : Freq → ℂ) (k : Freq) :=
  ∑ p ∈ (pairs D).filter (fun p => gap p = k), a p.1 * conj (a p.2)

theorem gap_mem (D : ℕ) (p : Freq × Freq) (hp : p ∈ pairs D) :
    gap p ∈ box (2*D+1) := by
  obtain ⟨h1,h2⟩ := coords (mem_product.mp hp).1
  obtain ⟨h3,h4⟩ := coords (mem_product.mp hp).2
  rw [mem_box,height,gap,max_lt_iff]
  simp only [Prod.fst_sub,Prod.snd_sub]
  push_cast
  constructor
  · linarith only [abs_sub p.1.1 p.2.1,h1,h3]
  · linarith only [abs_sub p.1.2 p.2.2,h2,h4]

theorem cross (u v : Freq) (z : ℝ × ℝ) :
    character u z * conj (character v z) = character (u-v) z := by
  rw [character,character,Fejer.cross,character]
  simp only [Prod.fst_sub,Prod.snd_sub]
  push_cast
  congr 1
  ring

theorem pair_sum (D : ℕ) (a : Freq → ℂ) (z : ℝ × ℝ) :
    (↑(‖poly D a z‖^2):ℂ) =
    ∑ p ∈ pairs D, a p.1 * conj (a p.2) * character (gap p) z := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,sum_mul_sum,
    pairs,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only [gap]
  rw [map_mul,← cross]
  ring

theorem square_poly (D : ℕ) (a : Freq → ℂ) (z : ℝ × ℝ) :
    (↑(‖poly D a z‖^2):ℂ) = poly (2*D) (squareCoeff D a) z := by
  rw [pair_sum,← sum_fiberwise_of_maps_to (gap_mem D),poly]
  refine sum_congr rfl fun k _ => ?_
  rw [squareCoeff,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

end Lumen.Translate
end
