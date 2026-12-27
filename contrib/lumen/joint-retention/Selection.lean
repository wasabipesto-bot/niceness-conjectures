import Retention

/- Contributor: Lumen, model GPT-6
   Counting the discarded selection on the integer grid. -/
namespace Lumen.Retention
open Finset

/-- On a fixed strip |c*a-z*N| ≤ E the quotient identifies a. -/
private theorem identify (c E N z a a' : ℕ) (hc : 0 < c)
    (h : z*N ≤ c*a+E) (h' : z*N ≤ c*a'+E)
    (e : (c*a+E-z*N)/c = (c*a'+E-z*N)/c) : a = a' := by
  have b := Nat.lt_mul_div_succ (c*a+E-z*N) hc
  have b' := Nat.lt_mul_div_succ (c*a'+E-z*N) hc
  rw [e, Nat.mul_add, Nat.mul_one] at b
  rw [← e, Nat.mul_add, Nat.mul_one] at b'
  have d := Nat.mul_div_le (c*a+E-z*N) c
  have d' := Nat.mul_div_le (c*a'+E-z*N) c
  by_cases ha : a < a'
  · have g : c*a+c ≤ c*a' := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left c (show a+1 ≤ a' from ha)
    omega
  by_cases hb : a' < a
  · have g : c*a'+c ≤ c*a := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left c (show a'+1 ≤ a from hb)
    omega
  omega

theorem strip_card {c E N : ℕ} (hc : 0 < c) (hce : c ≤ E) (hen : E < N)
    (S : Finset ℕ) (z : ℕ → ℕ)
    (ok : ∀ a ∈ S, a < N ∧ c*a ≤ z a*N+E ∧ z a*N ≤ c*a+E) :
    S.card ≤ 6*E := by
  let A := range (c+1) ×ˢ range (2*E/c+1)
  let f (a : ℕ) := (z a, (c*a+E-z a*N)/c)
  have bound : S.card ≤ A.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨han,h1,h2⟩ := ok a ha
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        change z a < c+1
        by_contra! hn
        have h3 := Nat.mul_le_mul_right N hn
        rw [Nat.add_mul, Nat.one_mul] at h3
        have h4 := Nat.mul_lt_mul_of_pos_left han hc
        omega
      · exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (show c*a+E-z a*N ≤ 2*E by omega)))
    · intro a ha a' ha' hh
      obtain ⟨hz, he⟩ := Prod.mk.inj (show (z a, (c*a+E-z a*N)/c) =
          (z a', (c*a'+E-z a'*N)/c) from hh)
      rw [← hz] at he
      exact identify c E N (z a) a a' hc (ok a ha).2.2 (by rw [hz]; exact (ok a' ha').2.2) he
  apply bound.trans
  unfold A
  rw [card_product, card_range, card_range]
  calc
    _ ≤ 2*c*(2*E/c+1) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(c*(2*E/c)+c) := by ring
    _ ≤ 6*E := by have := Nat.mul_div_le (2*E) c; omega

/-- Denominator choice is arbitrary, including ties. The distance
    test is cleared of denominators. -/
theorem discard_count {R : ℕ} (hr : 4 ≤ R) (m z : ℕ → ℕ)
    (cap : ∀ a < R^210, 0 < m a ∧ m a ≤ R^100)
    (approx : ∀ a < R^210, 6*m a*a ≤ z a*R^210+R^110 ∧ z a*R^210 ≤ 6*m a*a+R^110) :
    ((range (R^210)).filter (fun a => ¬ keep R (m a))).card ≤ 24*R^209 := by
  have hr0 : 0 < R := by omega
  let S (t : ℕ) := (range (R^210)).filter (fun a => m a = t)
  have sub : ((range (R^210)).filter (fun a => ¬ keep R (m a))) ⊆
      (cover R 95).biUnion S := by
    intro a ha
    obtain ⟨ha', h⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨m a, mem_cover hr0 (cap a (mem_range.mp ha')).2 h,
      mem_filter.mpr ⟨ha',rfl⟩⟩
  have one (t : ℕ) : (S t).card ≤ 6*R^110 := by
    by_cases hem : S t = ∅
    · simp [hem]
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hem
    obtain ⟨han, he⟩ := mem_filter.mp ha
    have ht := cap a (mem_range.mp han)
    rw [he] at ht
    have cpos : 0 < 6*t := Nat.mul_pos (by decide) ht.1
    have cle : 6*t ≤ R^110 := by
      have h6 : 6 ≤ R^10 := le_trans (show 6 ≤ 4^10 by decide) (Nat.pow_le_pow_left hr 10)
      exact (Nat.mul_le_mul h6 ht.2).trans_eq (by ring)
    apply strip_card cpos cle (show R^110 < R^210 from
      Nat.pow_lt_pow_right (by omega) (by decide)) (S t) z
    intro x hx
    obtain ⟨hx', h⟩ := mem_filter.mp hx
    rw [← h]
    exact ⟨mem_range.mp hx', approx x (mem_range.mp hx')⟩
  calc
    _ ≤ ∑ t ∈ cover R 95, (S t).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _t ∈ cover R 95, 6*R^110 := sum_le_sum fun t _ => one t
    _ = (cover R 95).card * (6*R^110) := by simp
    _ ≤ 4*R^(95+4) * (6*R^110) := Nat.mul_le_mul_right _ (cover_card R 95 hr0)
    _ = _ := by ring

end Lumen.Retention
