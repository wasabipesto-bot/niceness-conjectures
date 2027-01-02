import SCWeighted

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

theorem small_drift (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    16/B ∈ Set.Icc (0:ℝ) (1/100) := by
  have h1 : 1600 ≤ b := calc
    1600 ≤ (32*1^4)^5 := by norm_num
    _ ≤ (32*T^4)^5 := by gcongr; omega
    _ ≤ b := hb
  have h2 := (show (1600:ℝ) ≤ b by exact_mod_cast h1).trans g.scale
  have hp : 0 < B := by linarith
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem weight_bound (hw : ∀ r, w r ≤ 1) (hv : v ≤ b) : weight w u v ≤ b := by
  have h : weight w u v ≤ ∑ _r ∈ Ico u v, (1:ℝ) := sum_le_sum fun r _ => hw r
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at h
  exact h.trans (by exact_mod_cast (Nat.sub_le v u).trans hv)

theorem upper (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b)
    (hj : j ∈ range n) (ha : Regular b T w (value q A B b j)) (hu : u ≤ v) (hv : v ≤ b)
    (hz : z ∈ segment (A+j) B) (hs : Lumen.CurvedUnits.slope q z = 1/a)
    (ha' : a ∈ Set.Icc (2/3:ℝ) 1) :
    cost q (A+j) B b w u v ≤ rate a/a * weight w u v + 12*b/(T:ℝ) + 128/5 := by
  have hp : 0 < a := by linarith only [ha'.1]
  have hh : 1/a ∈ Set.Icc (1:ℝ) (3/2) :=
    ⟨(one_le_div hp).mpr ha'.2,(div_le_iff₀ hp).mpr (by linarith only [ha'.1])⟩
  have he := weighted g hj ha hu hv hz hs hh (small_drift g ht hb)
  rw [one_div_one_div] at he
  have hB := scale_pos (of_grid g hj)
  have h' : 8/5*(16/B)*weight w u v ≤ 128/5 := by
    have h0 := (weight_bound (u:=u) (fun i => (g.mask i).2) hv).trans g.scale
    field_simp
    linarith only [h0]
  linarith only [h',he]

theorem slow_units (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b →
      ∀ z ∈ segment (A+j) B, ∀ a ∈ Set.Icc (2/3:ℝ) 1, Lumen.CurvedUnits.slope q z = 1/a →
      cost q (A+j) B b w u v ≤ rate a/a * weight w u v + 12*b/(T:ℝ) + 128/5 := by
  obtain ⟨E,hE,hc,hg⟩ := good_rows g ht hb
  exact ⟨E,hE,hc,fun j hj h u v hu hv z hz a ha hs =>
    upper g ht hb hj (hg j hj h) hu hv hz hs ha⟩

end Lumen.SlowChildren
end
