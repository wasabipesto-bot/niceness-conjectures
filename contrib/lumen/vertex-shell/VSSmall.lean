import VSCover

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

variable {s : Finset ℤ}

theorem local_bound (hb : 0 < β) (hs : ∀ u ∈ s, Resonant K R β u v) (z : ℤ) :
    (#(s.filter fun u => |vertex β v u - z| ≤ 2*β):ℝ) ≤ 9 := by
  apply short_interval
  intro u hu w hw huw
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  obtain ⟨h3,h4⟩ := mem_filter.mp hw
  have hgap := spacing hb (hs u h1) (hs w h3) huw
  have he : (w:ℝ)-u ≤ 8 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hgap,(abs_le.mp h2).2,(abs_le.mp h4).1]
  exact_mod_cast he

theorem spacing_bound (hK : 0 < K) (hb : 0 < β)
    (hs : ∀ u ∈ s, Resonant K R β u v) :
    (#s:ℝ) ≤ (8*β*K+1)*9 := by
  let m := ⌊4*β*K⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hc : ∀ u ∈ s, ∃ z ∈ Icc (-m) m, |vertex β v u - z| ≤ 2*β := by
    intro u hu
    obtain ⟨z,hz⟩ := (hs u hu).2.2.2.2.2
    have ht : |vertex β v u - z| ≤ 2*β :=
      hz.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    refine ⟨z,mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr ?_)),ht⟩
    rw [Int.cast_abs]
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hv := phase_size hb (hs u hu)
    rw [abs_le] at ht hv ⊢
    constructor <;> linarith only [ht.1,ht.2,hv.1,hv.2,mul_le_mul_of_nonneg_left hk hb.le]
  refine (cover (s:=s) (t:=Icc (-m) m) (B:=9) (fun z u => |vertex β v u - z| ≤ 2*β) hc
    (fun z _ => local_bound hb hs z)).trans ?_
  rw [box_size hm]
  have hm' : (m:ℝ) ≤ 4*β*K := Int.floor_le _
  linarith only [hm']

theorem small_beta (hK : 0 < K) (hR : 1 ≤ R) (he : R^3 = K)
    (hb : 0 < β) (hβ : β ≤ 1/R) (hs : ∀ u ∈ s, Resonant K R β u v) :
    (#s:ℝ) ≤ 81*R^2 := by
  have hr : 0 < R := by linarith
  have h1 : β*R ≤ 1 := (le_div_iff₀ hr).mp hβ
  refine (spacing_bound hK hb hs).trans ?_
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg R),
    one_le_pow₀ hR (n:=2)]

end Lumen.Shell
end
