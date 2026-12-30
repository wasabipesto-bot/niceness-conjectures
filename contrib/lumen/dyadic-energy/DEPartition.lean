import SEBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DyadicEnergy
open Finset Real Lumen.Intervals Lumen.ShellEnergy
open scoped BigOperators Classical
variable {i j m L : ℕ} {R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

def depth (L : ℕ) := if L = 0 then 0 else Nat.log 2 L + 1

def frequencies (L : ℕ) := (box (L+1)).filter fun p => 0 < height p

theorem mem_frequencies : p ∈ frequencies L ↔ 0 < height p ∧ height p ≤ (L:ℤ) := by
  rw [frequencies,mem_filter,mem_box]
  omega

theorem nonzero : 0 < height p ↔ p ≠ (0,0) := by
  obtain ⟨u,v⟩ := p
  simp only [height,lt_max_iff,abs_pos,ne_eq,Prod.mk.injEq]
  tauto

theorem axes (h : 0 < L) :
    ((L:ℤ),0) ∈ frequencies L ∧ (0,-(L:ℤ)) ∈ frequencies L := by
  simp only [mem_frequencies,height,abs_neg,abs_zero,abs_of_nonneg (Int.natCast_nonneg L)]
  omega

theorem scale_le (hj : j ∈ range (depth L)) : 2^j ≤ L := by
  by_cases h : L = 0
  · simp [depth,h] at hj
  rw [mem_range,depth,ite_eq_right h] at hj
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hj)).trans
    (Nat.pow_log_le_self 2 h)

theorem cutoff_lt (L : ℕ) : L < 2^(depth L) := by
  by_cases h : L = 0
  · simp [h,depth]
  rw [depth,ite_eq_right h]
  exact Nat.lt_pow_succ_log_self (by decide) L

theorem position (h : p ∈ frequencies L) :
    Nat.log 2 (height p).toNat ∈ range (depth L) ∧
    p ∈ band (2^(Nat.log 2 (height p).toNat)) := by
  obtain ⟨ha,hb⟩ := mem_frequencies.mp h
  have hp : (height p).toNat ≠ 0 := by omega
  have hl : L ≠ 0 := by omega
  have ht := Nat.pow_log_le_self 2 hp
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (height p).toNat
  rw [pow_succ,mul_comm] at hu
  rw [mem_range,depth,ite_eq_right hl,mem_band]
  refine ⟨Nat.lt_succ_of_le (Nat.log_mono_right (by omega)),?_,?_⟩
  · omega
  · have ha' : ((height p).toNat:ℤ) < 2*((2^Nat.log 2 (height p).toNat:ℕ):ℤ) := by
      exact_mod_cast hu
    omega

def piece (S : Finset (ℤ × ℤ)) (j : ℕ) := S.filter fun p => p ∈ band (2^j)

theorem piece_full (L j : ℕ) : piece (frequencies L) j = clipped (2^j) L := by
  ext p
  rw [piece,mem_filter,mem_frequencies,mem_band,mem_clipped]
  have hp : (0:ℤ) < ((2^j:ℕ):ℤ) := by positivity
  omega

theorem cover (hs : S ⊆ frequencies L) :
    (range (depth L)).biUnion (piece S) = S := by
  ext p
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,_,hj⟩
    exact (mem_filter.mp hj).1
  · intro hp
    obtain ⟨hj,hb⟩ := position (hs hp)
    exact ⟨_,hj,mem_filter.mpr ⟨hp,hb⟩⟩

theorem ordered (h : i < j) : Disjoint (piece S i) (piece S j) := by
  apply disjoint_left.mpr
  intro p hi hj
  have h1 := (mem_band.mp (mem_filter.mp hi).2).2
  have h2 := (mem_band.mp (mem_filter.mp hj).2).1
  have h3 : (2:ℤ)*((2^i:ℕ):ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
    rw [pow_succ,mul_comm] at h4
    exact_mod_cast h4
  exact h1.not_ge (h3.trans h2)

theorem disjoint (L : ℕ) (S : Finset (ℤ × ℤ)) :
    (range (depth L) : Set ℕ).PairwiseDisjoint (piece S) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

theorem partition (hs : S ⊆ frequencies L) (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ S, f p = ∑ j ∈ range (depth L), ∑ p ∈ piece S j, f p := by
  exact (congrArg (fun t : Finset (ℤ × ℤ) => ∑ p ∈ t, f p) (cover hs).symm).trans
    (sum_biUnion (disjoint L S))

end Lumen.DyadicEnergy
end
