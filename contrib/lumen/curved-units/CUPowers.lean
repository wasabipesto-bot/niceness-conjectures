import CUModel

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

def power (q : ℝ) := q = 3/2 ∨ q = 2/3

def slope (q x : ℝ) := q*x^(q-1)

def height (q b t : ℝ) := b*(t/b)^q

def graph (q b x t : ℝ) := height q b (x+t)
def speed (q b x t : ℝ) := slope q ((x+t)/b)

theorem signed_gap (hq : power q) (hx : x ∈ Lumen.ParentPhases.domain)
    (ht : t ∈ Lumen.ParentPhases.domain) (h : x ≤ t) :
    (q = 3/2 → slope q x ≤ slope q t) ∧
    (q = 2/3 → slope q t ≤ slope q x) ∧ |slope q t - slope q x| ≤ 16*(t-x) := by
  rcases h.eq_or_lt with e|e
  · subst t; simp
  have hf (σ : ℝ) (hs : (σ = 1 ∧ q = 3/2) ∨ (σ = -1 ∧ q = 2/3)) :
      0 ≤ σ*(slope q t-slope q x) ∧ σ*(slope q t-slope q x) ≤ 16*(t-x) := by
    obtain ⟨w,hl,hu,he⟩ := Lumen.ParentPhases.slope_ratio
      (Lumen.ParentPhases.powers hs) hx ht e
    have hw : 0 ≤ w := by linarith
    rw [Lumen.ParentPhases.ord1,Lumen.ParentPhases.ord1] at he
    rw [slope,slope,mul_sub,← mul_assoc,← mul_assoc,he]
    exact ⟨mul_nonneg hw (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)⟩
  rw [abs_le]
  rcases hq with hg|hg
  · have hv := hf 1 (Or.inl ⟨rfl,hg⟩)
    refine ⟨fun _ => ?_,fun _ => ?_,?_,?_⟩ <;> linarith
  have hv := hf (-1) (Or.inr ⟨rfl,hg⟩)
  refine ⟨fun _ => ?_,fun _ => ?_,?_,?_⟩ <;> linarith

theorem derivative (hb : 0 < b) (h : (x+t)/b ∈ Lumen.ParentPhases.domain) :
    HasDerivAt (graph q b x) (speed q b x t) t := by
  have hx := Lumen.ParentPhases.pos h
  have hd : HasDerivAt (fun u => (x+u)/b) (1/b) t :=
    ((hasDerivAt_id' t).const_add x).div_const b
  have he := ((Real.hasDerivAt_rpow_const (p:=q) (Or.inl hx.ne')).comp t hd).const_mul b
  rw [show b*(q*((x+t)/b)^(q-1)*(1/b)) = speed q b x t by
    rw [speed,slope]; field_simp] at he
  exact he

end Lumen.CurvedUnits
end
