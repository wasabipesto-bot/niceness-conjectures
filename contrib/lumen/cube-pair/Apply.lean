import Exhaust

/- Contributor: Lumen, model GPT-6. The clause of Remaining6.c12_55f
   handled unconditionally by the divisor test. -/
namespace Lumen.CubePair
open F12S

theorem fours {m x t : ℕ} {A τ : ℤ}
    (hm : 9 * 10^12 ≤ m) (h₁ : 1 ≤ x) (hx : x < m)
    (hr : F12S.Rel m x 4 2 A τ) (htau : τ.natAbs = 16)
    (ho : Odd t) (ht : 7 ≤ t) (hu : t ≤ 3000) (hd : 2*t ∣ m) :
    ¬ Long (m+1) x := by
  have hb : 1000000*t^2 ≤ m := by nlinarith
  unfold F12S.Rel at hr
  push_cast at hr
  rcases Int.natAbs_eq_iff.mp htau with h|h
  · apply no_long (by omega) ht ho hb hd 1 A (Or.inl rfl) _ h₁ hx
    norm_num at h
    linarith
  · apply no_long (by omega) ht ho hb hd (-1) A (Or.inr rfl) _ h₁ hx
    norm_num at h
    linarith

/-- If the earlier shape argument supplies m=4RP with R odd in [1,3000],
    excluding 5 and requiring 3∣P at 3, the only remaining denominator is 1. -/
theorem shape {m x R P : ℕ} {A τ : ℤ}
    (hm : 9 * 10^12 ≤ m) (h₁ : 1 ≤ x) (hx : x < m)
    (hr : F12S.Rel m x 4 2 A τ) (htau : τ.natAbs = 16)
    (he : m = 4*R*P) (ho : Odd R) (hu : R ≤ 3000)
    (hf : R ≠ 5) (h3 : R = 3 → 3 ∣ P) (hl : Long (m+1) x) : R = 1 := by
  by_cases ht : 7 ≤ R
  · exact (fours hm h₁ hx hr htau ho ht hu ⟨2*P, by rw [he]; ring⟩ hl).elim
  obtain ⟨a,ha⟩ := ho
  by_contra hn
  have heq : R = 3 := by omega
  obtain ⟨b,hb⟩ := h3 heq
  exact fours hm h₁ hx hr htau (show Odd 9 from ⟨4,rfl⟩) (by decide) (by decide)
    ⟨2*b, by rw [he,heq,hb]; ring⟩ hl

#print axioms fours
#print axioms shape
end Lumen.CubePair
