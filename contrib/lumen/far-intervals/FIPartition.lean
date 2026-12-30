import NVNear

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Intervals
open Finset Real Lumen.KL Lumen.NearVertex
open scoped BigOperators Classical
variable {i j m : ℕ} {u v : ℤ} {R N ξ w K : ℝ}

def start (w : ℝ) (i : ℕ) := 1/2 + (i:ℝ)*w

def weight (ξ N w : ℝ) (i : ℕ) :=
  (#(window ξ N (start w i) w):ℝ) / (#(window ξ N (1/2) (1/4)):ℝ)

def energy (R N ξ w : ℝ) (u v : ℤ) (i : ℕ) :=
  weight ξ N w i * ‖average R N ξ (start w i) w u v‖^2

theorem step_le (hw : 0 < w) (hij : i < j) : start w i + w ≤ start w j := by
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold start
  linarith only [mul_le_mul_of_nonneg_right h hw.le]

theorem interior (hw : 0 < w) (hm : (m:ℝ)*w = 1/4) (hi : i ∈ range m)
    {t : ℝ} (h : t ∈ Set.Ico (start w i) (start w i + w)) : 1/2 ≤ t ∧ t < 3/4 := by
  have hh := step_le hw (mem_range.mp hi)
  unfold start at hh
  have hh' := h.1
  unfold start at hh'
  exact ⟨by linarith only [hh',show 0 ≤ (i:ℝ)*w by positivity],
    by linarith only [hh,hm,show t < 1/2+(i:ℝ)*w+w from h.2]⟩

theorem cover (hn : 0 < N) (hw : 0 < w) (hm : (m:ℝ)*w = 1/4) (ξ : ℝ) :
    (range m).biUnion (fun i => window ξ N (start w i) w) = window ξ N (1/2) (1/4) := by
  ext k
  rw [mem_biUnion,mem_window hn]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨hl,hr⟩ := interior hw hm hi ((mem_window hn).mp h)
    exact ⟨hl,by linarith only [hr]⟩
  · rintro ⟨hl,hr⟩
    let y := (sample ξ N k - 1/2)/w
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hw.le
    have ha := (le_div_iff₀ hw).mp (Nat.floor_le hy)
    have hb := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one y)
    refine ⟨⌊y⌋₊,mem_range.mpr ?_,(mem_window hn).mpr ?_⟩
    · exact Nat.cast_lt (α := ℝ) |>.mp ((Nat.floor_le hy).trans_lt
        ((div_lt_iff₀ hw).mpr (by linarith only [hm,hr])))
    · unfold start
      constructor <;> linarith only [ha,hb]

theorem disjoint (hn : 0 < N) (hw : 0 < w) (m : ℕ) (ξ : ℝ) :
    (range m : Set ℕ).PairwiseDisjoint (fun i => window ξ N (start w i) w) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro k hi hj
  obtain ⟨a,b⟩ := (mem_window hn).mp hi
  obtain ⟨c,d⟩ := (mem_window hn).mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact b.not_ge ((step_le hw h).trans c)
  · exact d.not_ge ((step_le hw h).trans a)

theorem full_count (hn : 0 < N) (hw : 0 < w) (hm : (m:ℝ)*w = 1/4)
    (hnw : 2 ≤ N*w) (ξ : ℝ) : N/8 ≤ (#(window ξ N (1/2) (1/4)):ℝ) := by
  have h : 0 < m := Nat.pos_of_ne_zero (by intro h; subst m; norm_num at hm)
  have he : (1:ℝ) ≤ m := by exact_mod_cast h
  have hf : w ≤ 1/4 := by linarith only [mul_le_mul_of_nonneg_right he hw.le,hm]
  linarith only [(abs_lt.mp (window_card hn (by norm_num : (0:ℝ)<1/4) ξ (1/2))).1,
    hnw,mul_le_mul_of_nonneg_left hf hn.le]

theorem weight_sum (hn : 0 < N) (hw : 0 < w) (hm : (m:ℝ)*w = 1/4)
    (hnw : 2 ≤ N*w) (ξ : ℝ) : ∑ i ∈ range m, weight ξ N w i = 1 := by
  have ha := card_biUnion (disjoint hn hw m ξ)
  rw [cover hn hw hm] at ha
  unfold weight
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum,← ha,← div_eq_mul_inv]
  exact div_self (ne_of_gt (lt_of_lt_of_le (by positivity) (full_count hn hw hm hnw ξ)))

theorem weight_nonneg (ξ N w : ℝ) (i : ℕ) : 0 ≤ weight ξ N w i := by
  unfold weight
  positivity

theorem weight_bound (hn : 0 < N) (hw : 0 < w) (hm : (m:ℝ)*w = 1/4)
    (hnw : 2 ≤ N*w) (ξ : ℝ) (i : ℕ) : weight ξ N w i ≤ 12*w := by
  have h := full_count hn hw hm hnw ξ
  rw [weight,div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
  linarith only [hnw,(abs_lt.mp (window_card hn hw ξ (start w i))).2,
    mul_le_mul_of_nonneg_right h hw.le]

end Lumen.Intervals
end
