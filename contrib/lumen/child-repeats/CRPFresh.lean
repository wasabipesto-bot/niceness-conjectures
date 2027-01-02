import CRPLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D : Finset ℕ}

variable (c : Cover q B b P Q u v)
include c

theorem new_digits {H : Finset ℕ} (hi : i ∈ fresh q B b P Q D H u v)
    (hx : x ∈ Set.Ico (fast q B b P i).lo (fast q B b P i).hi)
    (hy : y ∈ Set.Ico (slow q B b P i).lo (slow q B b P i).hi) :
    ⌊x⌋₊ = b*P+i ∧ ⌊y⌋₊ = b*Q + label q B b P Q i ∧
    i < b ∧ label q B b P Q i < b ∧ i ≠ label q B b P Q i ∧
    i ∉ D ∪ H ∧ label q B b P Q i ∉ D ∪ H := by
  obtain ⟨h,he,h1,h2⟩ := mem_filter.mp hi
  obtain ⟨fx,fy,ix,iy,dx,dy⟩ := Lumen.ChildMatch.floors c h hx hy
  exact ⟨fx,fy,ix,iy,Ne.symm he,fun hm => (mem_union.mp hm).elim dx h1,
    fun hm => (mem_union.mp hm).elim dy h2⟩

theorem local_count (ha : Away q B b P u v K) (hK : 0 < K) (H : Finset ℕ)
    (hcost : 1000*(K+2*#H) ≤ b)
    (hcount : 6/1000*(b:ℝ) ≤ (#(both q B b P Q D u v):ℝ)) :
    5/1000*(b:ℝ) ≤ (#(fresh q B b P Q D H u v):ℝ) := by
  have h1 : 1000*((K:ℝ)+2*#H) ≤ b := by exact_mod_cast hcost
  have h2 : (#(both q B b P Q D u v):ℝ) ≤ (#(fresh q B b P Q D H u v):ℝ) + K + 2*#H :=
    by exact_mod_cast loss c ha hK D H
  linarith only [hcount,h1,h2]

end Lumen.ChildRepeats
end
