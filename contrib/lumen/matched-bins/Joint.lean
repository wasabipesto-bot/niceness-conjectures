import Selected

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched
open Niceness Finset Lumen.Full Lumen.Selected

/-- One row fixes a counted low outcome and all lower choices. Its
weight includes the visible shift and excludes the last d shift digits.
The prefix probability is allowed to depend on the entire shift. -/
theorem joint {α : Type*} (rows : Finset α) (weight : α → ℝ)
    (good : α → Finset ℕ) (pre : α → ℕ → ℝ) (L p d : ℕ) (a : ℝ)
    (hp : 0 < p) (ha : 0 ≤ a)
    (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (hc : ∀ i ∈ rows, L^d ≤ (good i).card)
    (hb : ∀ i ∈ rows, ∀ H ∈ good i, a ≤ pre i H) :
    (∑ i ∈ rows, weight i) * (L / (p : ℝ))^d * a ≤
      ∑ i ∈ rows, weight i * ((∑ H ∈ good i, pre i H) / (p : ℝ)^d) := by
  rw [sum_mul,sum_mul,div_pow]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((good i).card : ℝ) * a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc i hi) ha
    _ = ∑ _ ∈ good i, a := by simp
    _ ≤ _ := sum_le_sum (hb i hi)

/-- Full pinned equivalence at any grid shift and for any fitted suffix. -/
theorem full_pair {b s x y : ℕ} {Z T M U V : Finset ℕ}
    (h10 : b = 10*s) (hs : 0 < s)
    (hx1 : b^s ≤ 2*x) (hx2 : x < b^s) (hy : y < b^s)
    (hr : x+y ≡ 0 [MOD b-1])
    (hZT : Disjoint Z T) (hZM : Disjoint Z M) (hTM : Disjoint T M)
    (hn : (common b x s).Nodup) (hl : (low b y s).Nodup)
    (hu : U ⊆ M) (hv : V ⊆ M)
    (hd : key b s x ⊆ Z ∪ U) (hu' : U ⊆ key b s x)
    (he : (low b y s).toFinset ⊆ T ∪ V) (hv' : V ⊆ (low b y s).toFinset)
    (hw : ∀ w ∈ joinWindow b x y, w ∈ T \ (low b y s).toFinset) :
    JoinPasses b x y ↔ Disjoint U V := by
  have hf : rootLen b / 2 = s := by unfold rootLen; omega
  unfold JoinPasses
  rw [hf,forced_exact hf]
  constructor
  · rintro ⟨_, h, _⟩
    exact disjoint_left.mpr fun w wU wV => (List.nodup_append.mp h).2.2 w
      (List.mem_toFinset.mp (hv' wV)) w (List.mem_toFinset.mp (hu' wU)) rfl
  intro h
  refine ⟨band h10 hs hx1 hx2 hy hr, List.nodup_append.mpr ⟨hl, hn, ?_⟩, ?_⟩
  · intro w hw₁ v hv₁ eq
    subst v
    rcases mem_union.mp (he (List.mem_toFinset.mpr hw₁)) with ht | hV <;>
      rcases mem_union.mp (hd (List.mem_toFinset.mpr hv₁)) with hz | hU
    · exact disjoint_left.mp hZT hz ht
    · exact disjoint_left.mp hTM ht (hu hU)
    · exact disjoint_left.mp hZM hz (hv hV)
    · exact disjoint_left.mp h hU hV
  · intro w hm hwin
    obtain ⟨ht, he'⟩ := mem_sdiff.mp (hw w hwin)
    rcases List.mem_append.mp hm with hlow | hcommon
    · exact he' (List.mem_toFinset.mpr hlow)
    rcases mem_union.mp (hd (List.mem_toFinset.mpr hcommon)) with hz | hU
    · exact disjoint_left.mp hZT hz ht
    · exact disjoint_left.mp hTM ht (hu hU)

end Lumen.Matched
