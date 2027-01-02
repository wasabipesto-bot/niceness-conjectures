import FMEnd

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

variable (h : Band q u v)
include h

theorem band_domain (hx : x ∈ Set.Icc u v) : x ∈ Lumen.ParentPhases.domain :=
  ⟨h.lo.trans hx.1,hx.2.trans h.hi⟩

theorem band_slope (hx : x ∈ Set.Icc u v) :
    2/3 ≤ Lumen.CurvedUnits.slope q x ∧ Lumen.CurvedUnits.slope q x ≤ 1 := by
  have hl := signed_gap h.exponent (band_domain h (Set.left_mem_Icc.mpr (hx.1.trans hx.2)))
    (band_domain h hx) hx.1
  have hr := signed_gap h.exponent (band_domain h hx)
    (band_domain h (Set.right_mem_Icc.mpr (hx.1.trans hx.2))) hx.2
  rcases h.exponent with hq|hq
  · exact ⟨h.first.1.trans (hl.1 hq),(hr.1 hq).trans h.last.2⟩
  exact ⟨h.last.1.trans (hr.2.1 hq),(hl.2.1 hq).trans h.first.2⟩

theorem slow (hb : 0 < b) (hx : b*u ≤ x) (hy : y ≤ b*v) (he : x ≤ y) :
    height q b y - height q b x ≤ y-x := by
  rcases he.eq_or_lt with e|e
  · subst y; simp
  have inside (t : ℝ) (ht : t ∈ Set.Icc x y) : t/b ∈ Set.Icc u v := by
    rw [Set.mem_Icc,le_div_iff₀ hb,div_le_iff₀ hb,mul_comm u b,mul_comm v b]
    exact ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt (height q b) (Lumen.CurvedUnits.slope q (t/b)) t := by
    have h0 : (0+t)/b ∈ Lumen.ParentPhases.domain := by
      rw [zero_add]
      exact band_domain h (inside _ ht)
    have h' := derivative (q:=q) hb h0
    rw [show graph q b 0 = height q b by funext r; simp only [graph,zero_add],speed,zero_add] at h'
    exact h'
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (height q b)
    (fun t => Lumen.CurvedUnits.slope q (t/b)) e
    (fun t hm => (hd t hm).continuousAt.continuousWithinAt)
    (fun t hm => hd t (Set.Ioo_subset_Icc_self hm))
  have ha := (band_slope h (inside t (Set.Ioo_subset_Icc_self ht))).2
  rwa [ht',div_le_iff₀ (sub_pos.mpr e),one_mul] at ha

end Lumen.FirstMass
end
