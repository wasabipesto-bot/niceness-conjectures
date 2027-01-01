import PPCurve

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentPhases
open Finset Real Lumen.KL
open scoped Classical ComplexConjugate
variable {g u v : ℝ → ℝ} {q σ x y A b B h r s t : ℝ} {n : ℕ}

def coord (b B r t : ℝ) := (t+r/b)/B

def phase (g : ℝ → ℝ) (b B h r t : ℝ) := h*(b*B)*g (coord b B r t)

def speed (u : ℝ → ℝ) (b B h r t : ℝ) := h*b*u (coord b B r t)

def bend (v : ℝ → ℝ) (b B h r t : ℝ) := h*b/B*v (coord b B r t)

theorem location (hb : 0 < b) (hB : 0 < B) (hr : 0 ≤ r) (hr' : r ≤ b)
    (hl : B/8 ≤ t) (hu : t+1 ≤ B) : coord b B r t ∈ domain := by
  have h1 := (div_le_one hb).mpr hr'
  have h0 := div_nonneg hr hb.le
  rw [coord,domain,Set.mem_Icc,le_div_iff₀ hB,div_le_iff₀ hB]
  constructor <;> linarith

theorem width (hb : 0 < b) (hB : 0 < B) (r s t : ℝ) :
    coord b B s t - coord b B r t = (s-r)/(b*B) := by
  unfold coord
  field_simp
  ring

theorem moves (hb : 0 < b) (hB : 0 < B) (hrs : r < s) (t : ℝ) :
    coord b B r t < coord b B s t := by
  rw [← sub_pos,width hb hB]
  exact div_pos (sub_pos.mpr hrs) (by positivity)

theorem along (hB : 0 < B) (hc : Curved g u v) (h : ℝ) (hx : coord b B r t ∈ domain) :
    HasDerivAt (phase g b B h r) (speed u b B h r t) t ∧
    HasDerivAt (speed u b B h r) (bend v b B h r t) t := by
  have hd : HasDerivAt (coord b B r) (1/B) t :=
    ((hasDerivAt_id' t).add_const (r/b)).div_const B
  constructor
  · have h1 := ((hc.first _ hx).comp t hd).const_mul (h*(b*B))
    rw [show h*(b*B)*(u (coord b B r t)*(1/B)) = speed u b B h r t by
      unfold speed; field_simp] at h1
    exact h1
  · have h2 := ((hc.second _ hx).comp t hd).const_mul (h*b)
    rw [show h*b*(v (coord b B r t)*(1/B)) = bend v b B h r t by
      unfold bend; ring] at h2
    exact h2

theorem slope_ratio (hc : Curved g u v) (hx : x ∈ domain) (hy : y ∈ domain) (hlt : x < y) :
    ∃ w : ℝ, 1/5 ≤ w ∧ w ≤ 16 ∧ u y - u x = w*(y-x) := by
  have hsub : Set.Icc x y ⊆ domain := Set.Icc_subset_Icc hx.1 hy.2
  have hder := fun z hz => hc.second z (hsub hz)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope u v hlt
    (fun z hm => (hder z hm).continuousAt.continuousWithinAt)
    (fun z hm => hder z (Set.Ioo_subset_Icc_self hm))
  have hv := hc.bounds z (hsub (Set.Ioo_subset_Icc_self hz))
  exact ⟨v z,hv.1,hv.2,by rw [he,div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']⟩

end Lumen.ParentPhases
end
