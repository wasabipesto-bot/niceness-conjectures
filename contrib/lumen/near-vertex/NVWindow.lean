import NVGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

variable {x D : ℝ}

def window (ξ N x w : ℝ) : Finset ℤ := Ico ⌈N*x-ξ⌉ ⌈N*(x+w)-ξ⌉

def average (R N ξ x w : ℝ) (u v : ℤ) :=
  (∑ j ∈ window ξ N x w, term R N ξ u v j) / (#(window ξ N x w):ℂ)

theorem mem_window (hn : 0 < N) :
    j ∈ window ξ N x w ↔ x ≤ sample ξ N j ∧ sample ξ N j < x+w := by
  rw [window,mem_Ico,Int.ceil_le,Int.lt_ceil,sample,le_div_iff₀ hn,div_lt_iff₀ hn]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem window_consecutive (ξ N x w : ℝ) : Consecutive (window ξ N x w) := by
  intro i hi k hk j hij hjk
  exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans hij,hjk.trans_lt (mem_Ico.mp hk).2⟩

theorem window_close (hn : 0 < N) (h : x-w ≤ center u v ∧ center u v ≤ x+2*w) (ξ : ℝ) :
    Close (window ξ N x w) ξ N w u v := by
  intro j hj
  obtain ⟨h1,h2⟩ := (mem_window hn).mp hj
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h.1,h.2]

theorem window_card (hn : 0 < N) (hw : 0 < w) (ξ x : ℝ) :
    |(#(window ξ N x w):ℝ) - N*w| < 1 := by
  have he : ⌈N*x-ξ⌉ ≤ ⌈N*(x+w)-ξ⌉ :=
    Int.ceil_mono (by linarith only [mul_pos hn hw])
  rw [window,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr he),
    Int.cast_sub,abs_lt]
  constructor <;> linarith only [Int.le_ceil (N*x-ξ),Int.ceil_lt_add_one (N*x-ξ),
    Int.le_ceil (N*(x+w)-ξ),Int.ceil_lt_add_one (N*(x+w)-ξ)]

theorem normalize {B : ℝ} (hn : 0 < N) (hw : 0 < w) (hnw : 2 ≤ N*w)
    (hb : ‖∑ j ∈ window ξ N x w, term R N ξ u v j‖ ≤ B) :
    ‖average R N ξ x w u v‖ ≤ 2*B/(N*w) := by
  have hc : N*w ≤ 2*(#(window ξ N x w):ℝ) := by
    linarith only [hnw,(abs_lt.mp (window_card hn hw ξ x)).1]
  have hp : 0 < (#(window ξ N x w):ℝ) := by linarith only [hnw,hc]
  rw [average,norm_div,Complex.norm_natCast,div_le_div_iff₀ hp (mul_pos hn hw)]
  refine (mul_le_mul_of_nonneg_right hb (mul_pos hn hw).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc ((norm_nonneg _).trans hb)]

theorem shell_bounds (hv : v ≠ 0)
    (hK : K ≤ max |(u:ℝ)| |(v:ℝ)| ∧ max |(u:ℝ)| |(v:ℝ)| < 2*K)
    (hc : 1/4 ≤ center u v ∧ center u v ≤ 1) :
    K ≤ 3*|(v:ℝ)| ∧ |(v:ℝ)| ≤ 2*K := by
  have he : center u v * (3*v:ℝ) = -(u:ℝ) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hv))
  have h := congrArg abs he
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_nonneg (by linarith only [hc.1] : 0 ≤ center u v)] at h
  refine ⟨hK.1.trans (max_le ?_ ?_), (max_le_iff.mp hK.2.le).2⟩
  · rw [← h]
    exact mul_le_of_le_one_left (by positivity) hc.2
  · linarith only [abs_nonneg (v:ℝ)]

end Lumen.NearVertex
end
