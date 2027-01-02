import FVMass

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

open Lumen.GridStart (fraction proportions)
open Lumen.GridRows (wide)

theorem omissions (hz : Z ⊆ range b) (hc : 7*b ≤ 10*#Z) :
    (#(omitted b Z):ℝ) ≤ 3/10*b := by
  have h : 10*#(omitted b Z) ≤ 3*b := by
    rw [omitted,card_sdiff_of_subset hz,card_range]
    omega
  have h' : 10*(#(omitted b Z):ℝ) ≤ 3*b := by exact_mod_cast h
  linarith only [h']

theorem grid_fraction {N : ℝ} (hb : threshold ≤ (b:ℝ)) (hz : (#(omitted b Z):ℝ) ≤ 3/10*b)
    (hn : 3200*(b:ℝ) ≤ N) (ξ : ℝ) :
    1/200 ≤ (#(Lumen.GridRows.good b 1 Z N ξ):ℝ) / #(wide N ξ) := by
  have h5 : 5 ≤ N := by linarith only [large hb,hn]
  have hp : 0 < b := by exact_mod_cast (by linarith only [large hb] : (0:ℝ) < b)
  have h := (abs_le.mp (proportions hp h5 1 Z ξ)).1
  rw [pow_one] at h
  have he : 8*(b:ℝ)/N ≤ 1/400 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hn]
  linarith only [h,he,first_fraction hb hz]

theorem alphabet (hb : threshold ≤ (b:ℝ)) (hz : Z ⊆ range b) (hc : 7*b ≤ 10*#Z) :
    1/132 ≤ fraction b 1 Z ∧
    ∀ N : ℝ, 3200*(b:ℝ) ≤ N → ∀ ξ : ℝ,
      1/200 ≤ (#(Lumen.GridRows.good b 1 Z N ξ):ℝ) / #(wide N ξ) :=
  ⟨first_fraction hb (omissions hz hc),fun _ hn => grid_fraction hb (omissions hz hc) hn⟩

end Lumen.FirstVolume
end
