import KLGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

def inc (f : ℕ → ℝ) (j : ℕ) := f (j+1) - f j

def Gaps (n : ℕ) (μ : ℝ) (d : ℕ → ℝ) :=
  (∀ j, j+1 < n → μ ≤ d (j+1) - d j) ∨
  (∀ j, j+1 < n → μ ≤ d j - d (j+1))

def Span (n : ℕ) (V : ℝ) (d : ℕ → ℝ) :=
  ∀ i < n, ∀ j < n, d i - d j ≤ V

def Rising (n : ℕ) (d : ℕ → ℝ) := ∀ i j, i ≤ j → j < n → d i ≤ d j

theorem across (hg : ∀ j, j+1 < n → μ ≤ d (j+1) - d j)
    (hij : i ≤ j) (hj : j < n) :
    ((j:ℝ)-i)*μ ≤ d j - d i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega),hg j hj]

theorem ordered (hp : 0 < μ) (hg : Gaps n μ d) :
    Rising n d ∨ Rising n (fun i => -d i) := by
  have aux {e : ℕ → ℝ} (he : ∀ j, j+1 < n → μ ≤ e (j+1) - e j) : Rising n e := by
    intro i j hij hj
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) hp.le).trans
      (across he hij hj))
  exact hg.imp aux (fun h => aux (fun j hj => by linarith only [h j hj]))

theorem separated (hg : Gaps n μ d) (hij : i ≤ j) (hj : j < n) :
    ((j:ℝ)-i)*μ ≤ d j - d i ∨ ((j:ℝ)-i)*μ ≤ d i - d j := by
  rcases hg with h | h
  · exact Or.inl (across h hij hj)
  · right
    have he := across (d:=fun k => -d k) (μ:=μ)
      (fun k hk => by linarith only [h k hk]) hij hj
    linarith only [he]

theorem hull (hs : s.Nonempty) : s ⊆ Icc (s.min' hs) (s.max' hs) :=
  fun _ hj => mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩

theorem narrow {x : ℝ} (hp : 0 < μ) (hd : 0 < δ) (hg : Gaps n μ d)
    (hs : ∀ j ∈ s, j < n ∧ x ≤ d j ∧ d j ≤ x+δ) :
    (#s:ℝ) ≤ 1+δ/μ := by
  rcases s.eq_empty_or_nonempty with rfl | he
  · simp only [card_empty,Nat.cast_zero]
    positivity
  let i := s.min' he
  let j := s.max' he
  have hi := hs i (min'_mem _ _)
  have hj := hs j (max'_mem _ _)
  have hij : i ≤ j := min'_le _ _ (max'_mem _ _)
  have h1 : (#s:ℝ) ≤ (j:ℝ)+1-i := by
    have h := card_le_card (hull he)
    rw [Nat.card_Icc] at h
    rw [le_sub_iff_add_le]
    exact_mod_cast (show #s+i ≤ j+1 by unfold i j at *; omega)
  have h2 : (j:ℝ)-i ≤ δ/μ := by
    rw [le_div_iff₀ hp]
    rcases separated hg hij hj.1 with h | h <;> linarith only [h,hi.2.1,hi.2.2,hj.2.1,hj.2.2]
  linarith only [h1,h2]

theorem simple (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ j ∈ s, wave (f j)‖ ≤ (#s:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [unit_wave]

end Lumen.Second
end
