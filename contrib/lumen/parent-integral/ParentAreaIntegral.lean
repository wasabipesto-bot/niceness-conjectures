import ParentAreaPartition

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentArea
open Finset Real MeasureTheory Lumen.PolyTest Lumen.ProductTest Lumen.Parent
open Lumen.Saving Lumen.DigitCenter
open scoped BigOperators Classical
variable {P b m i d : ℕ} {N ξ c γ : ℝ} {u a : Idx} {φ : ℝ × ℝ → ℂ} {z : ℝ × ℝ}

def mean (P : ℕ) (φ : ℝ × ℝ → ℂ) (u : Idx) :=
  (∫ z in tile P u, φ z) / (volume.real (tile P u) : ℂ)

theorem real_area (hp : 0 < P) (u : Idx) :
    volume.real (tile P u) = 1/(P:ℝ)^2 := by
  rw [Measure.real,area hp,ENNReal.toReal_ofReal (by positivity)]

theorem flat_cell (hp : 0 < P) (hu : u ∈ nodes P) (ht : Flat P φ) :
    Set.EqOn φ (fun _ => φ (point P u)) (tile P u) := by
  intro z hz
  have hc := corner hp u
  exact ht z _ (in_square hu hz) (node_in hu)
    (((mem_side hp).mp hz.1).trans ((mem_side hp).mp hc.1).symm)
    (((mem_side hp).mp hz.2).trans ((mem_side hp).mp hc.2).symm)

theorem flat_integrable (hp : 0 < P) (hu : u ∈ nodes P) (ht : Flat P φ) :
    IntegrableOn φ (tile P u) := by
  have hf : volume (tile P u) ≠ ⊤ := by rw [area hp]; exact ENNReal.ofReal_ne_top
  exact (integrableOn_const hf).congr_fun (flat_cell hp hu ht).symm (measurable_tile P u)

theorem parent_integrable (hp : 0 < P) (hb : 0 < b) (hu : u ∈ nodes P) (ht : Flat (P*b) φ) :
    IntegrableOn φ (tile P u) := by
  rw [partition hp hb,integrableOn_finset_iUnion]
  exact fun _ ha => flat_integrable (Nat.mul_pos hp hb) (combine_mem hu ha) ht

theorem integral_parent (hp : 0 < P) (hb : 0 < b) (hu : u ∈ nodes P) (ht : Flat (P*b) φ) :
    (∫ z in tile P u, φ z) =
      (1/((P:ℂ)*b)^2) * ∑ a ∈ nodes b, child P b φ u a := by
  have hx := Nat.mul_pos hp hb
  rw [partition hp hb,integral_biUnion_finset _
    (fun _ _ => measurable_tile _ _) (separate hp hb u)
    (fun _ ha => flat_integrable hx (combine_mem hu ha) ht),mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [setIntegral_congr_fun (measurable_tile _ _) (flat_cell hx (combine_mem hu ha) ht),
    setIntegral_const,real_area hx,Complex.real_smul,child]
  push_cast
  rfl

theorem identification (hp : 0 < P) (hb : 0 < b) (hu : u ∈ nodes P) (ht : Flat (P*b) φ) :
    mean P φ u = average P b φ u := by
  rw [mean,integral_parent hp hb hu ht,real_area hp,average]
  push_cast
  have hP : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hB : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp

end Lumen.ParentArea
end
