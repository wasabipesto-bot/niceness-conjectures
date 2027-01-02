import CUUnit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

structure Piece (q b A : ℝ) (n : ℕ) : Prop where
  exponent : power q
  low : b/8 ≤ A
  high : A+n ≤ b
  bounds : ∀ t ∈ Set.Icc A (A+n), 2/3 ≤ slope q (t/b) ∧ slope q (t/b) ≤ 1

def slopes (q b A : ℝ) (i : ℕ) := slope q ((A+i)/b)
def indicator (q b A : ℝ) (i : ℕ) :=
  hit (graph q b (A+i)) (speed q b (A+i))

variable (p : Piece q b A n)
include p

theorem subunit (hb : 0 < b) (hi : i ∈ range n) : Cell q b (A+i) := by
  have he : (i:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
  refine ⟨p.exponent,hb,p.low.trans (le_add_of_nonneg_right (by positivity)),
    by linarith only [p.high,he],?_⟩
  intro t ht
  exact p.bounds (A+i+t)
    ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) i,ht.1],by linarith only [he,ht.2]⟩

theorem slope_trend (hb : 0 < b) : Trend n (slopes q b A) := by
  have hl (i : ℕ) (hi : i ∈ range n) :
      (A+i)/b ∈ Lumen.ParentPhases.domain := by
    simpa only [add_zero] using location (subunit p hb hi) start_mem
  have aux (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) (h : i ≤ j) :=
    signed_gap p.exponent (hl i hi) (hl j hj)
      (div_le_div_of_nonneg_right (by exact add_le_add le_rfl (Nat.cast_le.mpr h)) hb.le)
  rcases p.exponent with hg|hg
  · exact Or.inl (fun _ hi _ hj he => (aux _ hi _ hj he).1 hg)
  exact Or.inr (fun _ hi _ hj he => (aux _ hi _ hj he).2.1 hg)

theorem slope_range (hb : 0 < b) : Slopes n (slopes q b A) := by
  intro i hi
  simpa only [speed,slopes,add_zero] using (subunit p hb hi).bounds 0 start_mem

theorem count (hk : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    |(∑ i ∈ range n, indicator q b A i) - ∑ i ∈ range n, rate (slopes q b A i)| ≤
      50*b/K + 64 := by
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have he := one_le_pow₀ (one_le_pow₀ h1 (n:=2)) (n:=4)
  have he' : (700:ℝ) ≤ 700*((K:ℝ)^2)^4 := by linarith
  have h320 : 320 ≤ b := by linarith only [pow_le_pow_left₀ (by norm_num) he' 2,hb]
  have hpos : 0 < b := by linarith
  have hw : Window A b n := by
    refine ⟨by linarith,p.low,?_⟩
    rw [Lumen.KL.point,mul_one]
    exact (add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le n 1))).trans p.high
  have hz : |(32:ℝ)/b| ≤ 1/10 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hpos]
    linarith
  refine (stable hw p.exponent (slope_range p hpos) (slope_trend p hpos) hz
    hk hb (indicator q b A) (fun i hi => unit_bound (subunit p hpos hi) h320)).trans ?_
  have hn : (n:ℝ) ≤ b := by linarith only [p.low,p.high,hpos]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (2:ℝ)*(32/b))).trans_eq ?_)
  field_simp
  norm_num

end Lumen.CurvedUnits
end
