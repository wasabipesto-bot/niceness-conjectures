import GDPoints

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

def band : Set ℝ := Set.Ico (1/2) (199/200)

theorem finite_volume (h : S ⊆ band) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [band,Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono h)

theorem interval_error (hn : 0 < N) (hc : S.OrdConnected) (hb : S ⊆ band)
    (hj : ∀ i, i ∈ J ↔ sample ξ N i ∈ S) :
    |(#J:ℝ) - N * volume.real S| ≤ 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have he : J = ∅ := by ext i; simp [hj]
    simp [he]
  have hl : BddBelow S := ⟨1/2,fun _ ht => (hb ht).1⟩
  have hu : BddAbove S := ⟨199/200,fun _ ht => (hb ht).2.le⟩
  have hac := csInf_le_csSup h hl hu
  have h1 := subset_Icc_csInf_csSup hl hu
  have h2 : Set.Ioo (sInf S) (sSup S) ⊆ S := by
    intro t ht
    obtain ⟨u,hu',hut⟩ := exists_lt_of_csInf_lt h ht.1
    obtain ⟨v,hv,htv⟩ := exists_lt_of_lt_csSup h ht.2
    exact hc.out hu' hv ⟨hut.le,htv.le⟩
  have hv : volume.real S = sSup S - sInf S := by
    have hv1 := measureReal_mono (μ:=volume) h1 (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hv2 := measureReal_mono h2 (finite_volume hb)
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hac)] at hv1
    rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hac)] at hv2
    exact le_antisymm hv1 hv2
  rw [hv,abs_le]
  have hlow := lower (J:=J) (ξ:=ξ) hn fun i hi => (hj i).mpr (h2 hi)
  have hupp := upper (J:=J) (ξ:=ξ) hn hac fun i hi => h1 ((hj i).mp hi)
  constructor <;> linarith

end Lumen.GridStart
end
