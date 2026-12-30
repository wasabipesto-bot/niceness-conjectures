import FIPartition

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Intervals
open Finset Real Lumen.KL Lumen.NearVertex
open scoped BigOperators Classical
variable {i j m : ℕ} {u v : ℤ} {R N ξ w K : ℝ}

variable {c : ℝ}

def leftSet (m : ℕ) (w c : ℝ) :=
  (range m).filter (fun i => start w i+2*w ≤ c)

def rightSet (m : ℕ) (w c : ℝ) :=
  (range m).filter (fun i => c+w ≤ start w i)

def middle (m : ℕ) (w c : ℝ) :=
  (range m).filter (fun i => start w i-w < c ∧ c < start w i+2*w)

theorem decompose (hw : 0 < w) (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f i = (∑ i ∈ leftSet m w c, f i) +
      (∑ i ∈ rightSet m w c, f i) + ∑ i ∈ middle m w c, f i := by
  let p := fun i => start w i+2*w ≤ c
  let q := fun i => c+w ≤ start w i
  let b := (range m).filter (fun i => ¬p i)
  have h1 : b.filter q = rightSet m w c := by
    ext i
    simp only [b,p,q,rightSet,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,by linarith only [h.2,hw]⟩,h.2⟩
  have h2 : b.filter (fun i => ¬q i) = middle m w c := by
    ext i
    simp only [b,p,q,middle,mem_filter,not_le]
    constructor
    · exact fun h => ⟨h.1.1,by linarith only [h.2],h.1.2⟩
    · exact fun h => ⟨⟨h.1,h.2.2⟩,by linarith only [h.2.1]⟩
  rw [add_assoc,← h1,← h2,sum_filter_add_sum_filter_not]
  exact (sum_filter_add_sum_filter_not (range m) p f).symm

theorem middle_card (hw : 0 < w) (m : ℕ) (c : ℝ) : #(middle m w c) ≤ 3 := by
  by_cases h : (middle m w c).Nonempty
  · let l := (middle m w c).min' h
    have hl := (mem_filter.mp (min'_mem (middle m w c) h)).2.2
    change start w l+2*w > c at hl
    have sub : middle m w c ⊆ Icc l (l+2) := by
      intro i hi
      refine mem_Icc.mpr ⟨min'_le _ _ hi,?_⟩
      have hi' := (mem_filter.mp hi).2.1
      by_contra! hlt
      have hh : (l:ℝ)+3 ≤ i := by exact_mod_cast hlt
      unfold start at hl hi'
      linarith only [hl,hi',mul_le_mul_of_nonneg_right hh hw.le]
    exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  simp [not_nonempty_iff_eq_empty.mp h]

theorem middle_weight (hn : 0 < N) (hw : 0 < w) (hm : (m:ℝ)*w = 1/4)
    (hnw : 2 ≤ N*w) (ξ c : ℝ) :
    ∑ i ∈ middle m w c, weight ξ N w i ≤ 36*w := by
  refine (sum_le_sum fun i _ => weight_bound hn hw hm hnw ξ i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : (#(middle m w c):ℝ) ≤ 3 := by exact_mod_cast middle_card hw m c
  linarith only [mul_le_mul_of_nonneg_right h hw.le]

def reciprocal (n : ℕ) : ℝ := 1/((n:ℝ)+1)

def harmonic (m : ℕ) := ∑ n ∈ range m, reciprocal n

theorem harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m := by
  unfold harmonic reciprocal
  exact sum_nonneg fun _ _ => by positivity

end Lumen.Intervals
end
