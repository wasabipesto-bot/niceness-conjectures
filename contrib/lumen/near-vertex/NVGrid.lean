import KLGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

def sample (ξ N : ℝ) (j : ℤ) := ((j:ℝ)+ξ)/N

def term (R N ξ : ℝ) (u v j : ℤ) := wave (phase R u v (sample ξ N j))

def Consecutive (s : Finset ℤ) :=
  ∀ i ∈ s, ∀ k ∈ s, ∀ j : ℤ, i ≤ j → j ≤ k → j ∈ s

theorem sample_mono (hn : 0 < N) (ξ : ℝ) : Monotone (sample ξ N) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (add_le_add_left (Int.cast_le.mpr h) ξ) hn.le

theorem cut (hs : Consecutive s) {p : ℤ → Prop} [DecidablePred p]
    (hp : ∀ i k, p i → p k → ∀ j, i ≤ j → j ≤ k → p j) :
    Consecutive (s.filter p) := by
  intro i hi k hk j h1 h2
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hs i hi k hk j h1 h2,hp i k hi' hk' j h1 h2⟩

/-- Reindex exactly the occupied integer interval, keeping the original
real span as the domain for the derivative tests. -/
theorem translate (hs : Consecutive s) (he : s.Nonempty) (R N ξ : ℝ) (u v : ℤ) :
    ∃ l ∈ s, ∃ r ∈ s, ∃ n : ℕ,
      spanGrid l ξ N n = Set.Ioo (sample ξ N l) (sample ξ N r) ∧
      ((n-1:ℕ):ℝ)/N = sample ξ N r - sample ξ N l ∧
      (∑ j ∈ s, term R N ξ u v j) =
        ∑ j ∈ range n, wave (phase R u v (((l:ℝ)+j+ξ)/N)) := by
  let l := s.min' he
  let r := s.max' he
  have hl : l ∈ s := min'_mem _ _
  have hr : r ∈ s := max'_mem _ _
  have hlr : l ≤ r := min'_le s _ hr
  have hb (j : ℤ) (hj : j ∈ s) : l ≤ j ∧ j ≤ r :=
    ⟨min'_le s _ hj,le_max' s _ hj⟩
  let n := (r-l).toNat+1
  have hd : ((n-1:ℕ):ℝ) = (r:ℝ)-l := by
    rw [show n-1 = (r-l).toNat by simp [n],← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega),Int.cast_sub]
  refine ⟨l,hl,r,hr,n,?_,?_,?_⟩
  · rw [spanGrid,hd,show (l:ℝ)+(r-l) = r by ring]
    rfl
  · rw [hd,sample,sample]
    ring
  · refine sum_bij' (fun i _ => (i-l).toNat) (fun j _ => l+j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := hb i hi
      rw [mem_range]
      unfold n
      omega
    · intro j hj
      rw [mem_range] at hj
      unfold n at hj
      exact hs l hl r hr _ (by omega) (by omega)
    · intro i hi
      have := hb i hi
      omega
    · intro j _
      omega
    · intro i hi
      have := hb i hi
      rw [term,sample,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,
        show (l:ℝ)+(i-l) = i by ring]

end Lumen.NearVertex
end
