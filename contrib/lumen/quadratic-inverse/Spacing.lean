import WeylTop.VanDerCorput

/- Contributor: Lumen, model GPT-6. C10.3 §2, equation (2). -/

open Finset WeylTop
namespace Lumen.Quadratic

/-- A finite subset of an interval with gaps at least q. -/
private theorem pack (s : Finset ℕ) (q : ℕ) (lo hi : ℝ)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → q ≤ j - i)
    (hlo : ∀ i ∈ s, lo ≤ (i : ℝ)) (hhi : ∀ i ∈ s, (i : ℝ) ≤ hi)
    (h : lo ≤ hi) :
    (s.card : ℝ) * q ≤ hi - lo + q := by
  induction s using Finset.induction_on_max generalizing hi with
  | empty => simp only [card_empty, Nat.cast_zero, zero_mul]; linarith [Nat.cast_nonneg (α := ℝ) q]
  | insert a s ha ih =>
    have hn : a ∉ s := fun hmem => (ha a hmem).false
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    have hahi := hhi a (mem_insert_self _ _)
    by_cases hs : s.Nonempty
    · have hs' : ∀ i ∈ s, (i : ℝ) ≤ (a : ℝ) - q := by
        intro i hmem
        have he := hgap i (mem_insert_of_mem hmem) a (mem_insert_self _ _) (ha i hmem)
        have : i + q ≤ a := by have := ha i hmem; omega
        exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
      obtain ⟨j, hj⟩ := hs
      have hb := ih ((a : ℝ) - q)
        (fun i hi k hk => hgap i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))
        (fun i hi => hlo i (mem_insert_of_mem hi)) hs'
        ((hlo j (mem_insert_of_mem hj)).trans (hs' j hj))
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
      linarith

/-- Use the first Dirichlet return. Its minimality will separate points in each fiber. -/
private theorem first_return (β η : ℝ) (hη : 0 < η) (h1 : η ≤ 1) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 8 / η ∧ distInt (q * β) < η / 8 ∧
      ∀ j : ℕ, 1 ≤ j → distInt (j * β) < η / 8 → q ≤ j := by
  classical
  let Q := ⌊8 / η⌋₊
  have h8 : (8 : ℝ) ≤ 8 / η := by rw [le_div_iff₀ hη]; linarith
  obtain ⟨k, hk, hkQ, hret⟩ := dirichlet β Q (Nat.le_floor (by push_cast; linarith))
  have hlt : 8 / η < Q + 1 := Nat.lt_floor_add_one _
  have hshort : distInt (k * β) < η / 8 := by
    apply hret.trans_lt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ hη).mp hlt]
  have hex : ∃ n : ℕ, 1 ≤ n ∧ distInt (n * β) < η / 8 := ⟨k, hk, hshort⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    fun j hj hd => Nat.find_min' hex ⟨hj, hd⟩⟩
  have hmin : Nat.find hex ≤ Q := (Nat.find_min' hex ⟨hk, hshort⟩).trans hkQ
  exact (Nat.cast_le.mpr hmin).trans (Nat.floor_le (by positivity))

private theorem count_returns (s : Finset ℕ) (q H : ℕ) (β ν ε : ℝ) (a : ℤ)
    (hq : 1 ≤ q) (hν : ν = q * β - a) (hn : ν ≠ 0)
    (hε : 0 ≤ ε) (hsmall : q * ε ≤ 1 / 4)
    (hH : ∀ i ∈ s, i ≤ H) (hgood : ∀ i ∈ s, distInt (i * β) ≤ ε)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → q ≤ j - i) :
    (s.card : ℝ) ≤ (|ν| * H + 2) * (2 * ε / |ν| + 1) := by
  let f : ℕ → ℤ := fun i => (q : ℤ) * round (i * β) - i * a
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hν' := abs_pos.mpr hn
  have key : ∀ i ∈ s, |(i : ℝ) * ν - f i| ≤ q * ε := by
    intro i hi
    have he : (i : ℝ) * ν - f i = q * (i * β - (round (i * β) : ℝ)) := by
      unfold f
      rw [hν]
      push_cast
      ring
    rw [he, abs_mul, abs_of_pos hq']
    exact mul_le_mul_of_nonneg_left (hgood i hi) hq'.le
  have himg : ((s.image f).card : ℝ) ≤ |ν| * H + 2 := by
    suffices ((s.image f).card : ℝ) ≤ 2 * (q * ε + H / 2 * |ν|) + 1 by linarith
    apply card_int_le _ (H / 2 * ν) _ (by positivity)
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hb : |(i : ℝ) - H / 2| ≤ H / 2 := by
      have hle : (i : ℝ) ≤ H := by exact_mod_cast hH i hi
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      _ = |-(i * ν - f i) + (i - H / 2) * ν| := by congr 1; ring
      _ ≤ |-(i * ν - f i)| + |(i - H / 2) * ν| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg, abs_mul]; exact add_le_add (key i hi)
                    (mul_le_mul_of_nonneg_right hb hν'.le)
  have hfib : ∀ z ∈ s.image f, ((s.filter (fun i => f i = z)).card : ℝ) ≤
      2 * ε / |ν| + 1 := by
    intro z _
    let t := s.filter fun i => f i = z
    let r := q * ε / |ν|
    have hr : 0 ≤ r := by unfold r; positivity
    have sub : t ⊆ s := filter_subset _ _
    have hnear : ∀ i ∈ t, |(i : ℝ) - z / ν| ≤ r := by
      intro i hi
      have he := key i (sub hi)
      rw [(mem_filter.mp hi).2] at he
      rw [show (i : ℝ) - z / ν = (i * ν - z) / ν by field_simp, abs_div]
      exact div_le_div_of_nonneg_right he hν'.le
    have hp := pack t q (z / ν - r) (z / ν + r)
      (fun i hi j hj => hgap i (sub hi) j (sub hj))
      (fun i hi => by linarith [(abs_le.mp (hnear i hi)).1])
      (fun i hi => by linarith [(abs_le.mp (hnear i hi)).2]) (by linarith)
    apply (mul_le_mul_iff_of_pos_right hq').mp
    exact hp.trans_eq (by unfold r; ring)
  rw [Finset.card_eq_sum_card_image f s]
  push_cast
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right himg (by positivity)

/-- C10.3 (2), also allowing zero tolerance. -/
theorem spacing (β η ε : ℝ) (H : ℕ) (hη : 0 < η) (h1 : η ≤ 1)
    (hε : 0 ≤ ε) (he : ε ≤ η / 32) (hH : 16 / η ≤ H)
    (hmany : η * H ≤ (((Icc 1 H).filter fun i : ℕ => distInt (i * β) ≤ ε).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 8 / η ∧ distInt (q * β) ≤ 16 * ε / (η * H) := by
  obtain ⟨q, hq, hsize, hret, hmin⟩ := first_return β η hη h1
  refine ⟨q, hq, hsize, ?_⟩
  let s := (Icc 1 H).filter fun i : ℕ => distInt (i * β) ≤ ε
  have hg : ∀ i ∈ s, distInt (i * β) ≤ ε := fun i hi => (mem_filter.mp hi).2
  have gap : ∀ i ∈ s, ∀ j ∈ s, i < j → q ≤ j - i := by
    intro i hi j hj hij
    apply hmin _ (by omega)
    refine (distInt_le _ (round (j * β) - round (i * β))).trans_lt ?_
    rw [Nat.cast_sub hij.le, Int.cast_sub,
      show ((j : ℝ) - i) * β - (round (j * β) - (round (i * β) : ℝ)) =
        (j * β - round (j * β)) - (i * β - round (i * β)) by ring]
    apply (abs_sub _ _).trans_lt
    change distInt (j * β) + distInt (i * β) < η / 8
    linarith [hg i hi, hg j hj]
  have hs : (q : ℝ) * ε ≤ 1 / 4 := by
    calc
      _ ≤ 8 / η * (η / 32) := by gcongr
      _ = 1 / 4 := by field_simp; ring
  let ν := q * β - round (q * β)
  change |ν| ≤ _
  change |ν| < _ at hret
  by_cases hn : ν = 0
  · rw [hn, abs_zero]; positivity
  have hv := abs_pos.mpr hn
  have hcount := count_returns s q H β ν ε (round (q * β)) hq rfl hn hε hs
    (fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).2) hg gap
  have hexp : (|ν| * H + 2) * (2 * ε / |ν| + 1) =
      2 * ε * H + |ν| * H + 4 * ε / |ν| + 2 := by field_simp; ring
  rw [hexp] at hcount
  have h16 := (div_le_iff₀ hη).mp hH
  have hpos : 0 < η * H := by linarith
  have hh := hmany.trans hcount
  have hb : η * H ≤ 16 * ε / |ν| := by
    rw [show 16 * ε / |ν| = 4 * (4 * ε / |ν|) by ring]
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) H),
      mul_le_mul_of_nonneg_right hret.le (Nat.cast_nonneg (α := ℝ) H)]
  rw [le_div_iff₀ hpos, mul_comm]
  exact (le_div_iff₀ hv).mp hb

#print axioms spacing
end Lumen.Quadratic
