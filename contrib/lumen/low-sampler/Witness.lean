import LiftsGrid

/- Contributor: Lumen, model GPT-6
   Use all forced digits, but test only the specified window positions. -/
namespace Lumen.Witness
open Niceness Lumen.Full Lumen.Selected Lumen.Cube Finset

def keep (I : Finset ℕ) (w : List ℕ) : Finset ℕ :=
  (I.filter fun j => j < w.length).image fun j => w[j]?.getD 0

def passes (I : Finset ℕ) (b x y : ℕ) : Prop :=
  x*b^(rootLen b / 2)+y ∈ Niceness.A b ∧ (forcedDigits b x y).Nodup ∧
    ∀ d ∈ forcedDigits b x y, d ∉ keep I (joinWindow b x y)

theorem all_entries (w : List ℕ) : keep (range w.length) w = w.toFinset := by
  ext d
  simp only [keep, mem_image, mem_filter, mem_range, and_self, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · intro hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi]; rfl⟩

theorem full (b x y : ℕ) :
    passes (range (rootLen b / 2)) b x y ↔ JoinPasses b x y := by
  have h : (joinWindow b x y).length = rootLen b / 2 := by simp [joinWindow]
  have he := all_entries (joinWindow b x y)
  rw [h] at he
  simp only [passes, JoinPasses, he, List.mem_toFinset]

def label (Z D U M : Finset ℕ) : Prop :=
  U ⊆ M ∧ D ⊆ Z ∪ U ∧ U ⊆ D

theorem pair {p Q b s h x η : ℕ} {I Z T M U V : Finset ℕ}
    (hb : b = p*Q) (h10 : b = 10*s) (hs : 0 < s)
    (hx : ∃ t, x = p^s*h + p^(2*s)*t)
    (hx1 : b^s ≤ 2*x) (hx2 : x < b^s) (hy : Q^s*η < b^s)
    (hr : x+Q^s*η ≡ 0 [MOD b-1])
    (hZT : Disjoint Z T) (hZM : Disjoint Z M) (hTM : Disjoint T M)
    (hn : (common b x s).Nodup) (hl : (low b (Q^s*η) s).Nodup)
    (hd : label Z (key b s x) U M)
    (he : label T (low b (Q^s*η) s).toFinset V M)
    (hw : keep I (win b Q s η h) ⊆ T \ (low b (Q^s*η) s).toFinset) :
    passes I b x (Q^s*η) ↔ Disjoint U V := by
  have hL : rootLen b = 2*s := by unfold rootLen; omega
  have hf : rootLen b / 2 = s := by omega
  rw [passes, hf, forced_exact hf, window hb hL (by omega) hx]
  constructor
  · rintro ⟨_, hn', _⟩
    refine disjoint_left.mpr fun d hu hv => ?_
    exact (List.nodup_append.mp hn').2.2 d (List.mem_toFinset.mp (he.2.2 hv))
      d (List.mem_toFinset.mp (hd.2.2 hu)) rfl
  · intro huv
    refine ⟨band h10 hs hx1 hx2 hy hr, List.nodup_append.mpr ⟨hl, hn, ?_⟩, ?_⟩
    · intro d h1 e h2 e1
      subst e
      rcases mem_union.mp (hd.2.1 (List.mem_toFinset.mpr h2)) with hz|hu <;>
        rcases mem_union.mp (he.2.1 (List.mem_toFinset.mpr h1)) with ht|hv
      · exact disjoint_left.mp hZT hz ht
      · exact disjoint_left.mp hZM hz (he.1 hv)
      · exact disjoint_left.mp hTM ht (hd.1 hu)
      · exact disjoint_left.mp huv hu hv
    · intro d hm hw'
      obtain ⟨ht, hh⟩ := mem_sdiff.mp (hw hw')
      rcases List.mem_append.mp hm with hl'|hd'
      · exact hh (List.mem_toFinset.mpr hl')
      rcases mem_union.mp (hd.2.1 (List.mem_toFinset.mpr hd')) with hz|hu
      · exact disjoint_left.mp hZT hz ht
      · exact disjoint_left.mp hTM ht (hd.1 hu)

/-- Double count successful (public and private seed, completed root)
pairs. F is the weight relative to uniform roots, q the product of
allowed fractions. M is the matching fraction of seeds. -/
theorem cancellation {α β : Type*} (S : Finset α) (G : Finset β)
    (good : β → Finset α) (F : β → ℝ) (q mass : α → β → ℝ)
    (M K N : ℝ) (hM : 0 < M) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hF : ∀ y ∈ G, 0 ≤ F y)
    (hm : ∀ a ∈ S, ∀ y ∈ G, 0 ≤ mass a y)
    (hsub : ∀ y ∈ G, good y ⊆ S)
    (hcount : ∀ y ∈ G, S.card * M ≤ ((good y).card : ℝ))
    (hprob : ∀ y ∈ G, ∀ a ∈ good y, mass a y * N * q a y = 1)
    (hcost : ∀ y ∈ G, ∀ a ∈ good y, F y * q a y ≤ K * M) :
    S.card * (∑ y ∈ G, F y) ≤
      K * N * ∑ a ∈ S, ∑ y ∈ G, mass a y := by
  rw [sum_comm (s := S), mul_sum, mul_sum]
  refine sum_le_sum (fun y hy => ?_)
  apply le_of_mul_le_mul_right _ hM
  calc
    _ = (S.card * M) * F y := by ring
    _ ≤ ((good y).card : ℝ) * F y := mul_le_mul_of_nonneg_right (hcount y hy) (hF y hy)
    _ = ∑ _a ∈ good y, F y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ good y, K * N * mass a y * M := by
      refine sum_le_sum (fun a ha => ?_)
      have hmq := hprob y hy a ha
      calc
        F y = F y * q a y * (mass a y * N) := by
          rw [show F y * q a y * (mass a y * N) =
            F y * (mass a y * N * q a y) by ring, hmq, mul_one]
        _ ≤ K * M * (mass a y * N) := mul_le_mul_of_nonneg_right (hcost y hy a ha)
          (mul_nonneg (hm a (hsub y hy ha) y hy) hN)
        _ = _ := by ring
    _ ≤ ∑ a ∈ S, K * N * mass a y * M :=
      sum_le_sum_of_subset_of_nonneg (hsub y hy) fun a ha _ =>
        mul_nonneg (mul_nonneg (mul_nonneg hK hN) (hm a ha y hy)) hM.le
    _ = _ := by rw [← sum_mul, ← mul_sum]

end Lumen.Witness
