import GridPack
import GridLine

/- Contributor: Lumen, model GPT-6
   The replacement for the grid count of C4.29 §4, issue 189. -/
namespace Lumen.Grid
open Lumen.Windows

theorem repair (b M K y₀ : ℕ) (X S : Finset ℕ) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (hk : 0 < K) (hK : K^6 ≤ b)
    (hm : X.card^6 ≤ b^10*M^3) (hm2 : 3 ≤ X.card) (hn : 55 ≤ S.card)
    (hx : ∀ x ∈ X, x < b^3) (hs : ∀ z ∈ S, M*z ≤ b^2)
    (A Q : ℤ) (hq : (M:ℤ)*Q = (b:ℤ)^3) (e : ℕ → ℤ)
    (hr : ∀ z ∈ S, (M:ℤ)*|A*z-Q*e z| ≤ (b:ℤ)*K)
    (hne : ∃ x ∈ S, 0 < x ∧ A*x-Q*e x ≠ 0)
    (eq : ∀ x ∈ X, ∀ u ∈ X, ∀ z ∈ S,
      window b (b^2) x (y₀+M*z) = window b (b^2) u (y₀+M*z)) :
    (X.card*S.card)^3 ≤ 1000^3*b^7 := by
  rcases gridLine hb hM S hs A Q hq e hr hne with ⟨hM',hn'⟩ | ⟨v,hv,hh⟩
  · exact box hb hk hK hm hM' hn'
  have he (z : ℕ) (hz : z ∈ S) : v*(z/v) = z := Nat.mul_div_cancel' (hh z hz).1
  let Y := S.image (fun z => z/v)
  have hc : Y.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x h y g hxy
    change x/v = y/v at hxy
    exact (he x h).symm.trans ((congrArg (v*·) hxy).trans (he y g))
  let V := M*v
  let W := min (b^2/V) (b*K/M)
  have hV : M ≤ V := Nat.le_mul_of_pos_right M hv
  have hy (w : ℕ) (h : w ∈ Y) : w ≤ W := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    refine le_min ((Nat.le_div_iff_mul_le (show 0 < V by omega)).mpr ?_)
      ((Nat.le_div_iff_mul_le hM).mpr ?_)
    · rw [mul_comm, show V = M*v from rfl, mul_assoc, he _ hz]
      exact hs z hz
    · rw [mul_comm]
      exact (hh z hz).2
  have hw : M*W ≤ b*K := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp (min_le_right _ _)
  have hVw : V*W ≤ b^2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (show 0 < V by omega)).mp (min_le_left _ _)
  rw [← hc] at hn ⊢
  by_contra! big
  refine progression X Y y₀ hx hy ?_ hb hM hk hK hm big hV hVw hw hm2 hn
  intro x h u g w l
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp l
  rw [show V = M*v from rfl, mul_assoc, he _ hz]
  exact eq x h u g z hz

#print axioms repair
/-- The first estimate (1) of C4.29 to the 24th power, and K ≤ T²/625000,
    imply the bounds used by repair. -/
theorem fromT {b m M K : ℕ} (hb : 130^8 ≤ b) (hM : 1 ≤ M)
    (ht : m^24 ≤ 130^24*b^37*M^12) (h : 625000*K*b^3*M ≤ m^2) :
    m^6 ≤ b^10*M^3 ∧ K^6 ≤ b := by
  have hb' : 0 < b := by omega
  constructor
  · by_contra! bad
    have hh := Nat.pow_lt_pow_left bad (by decide : (4:ℕ) ≠ 0)
    have hg := Nat.mul_le_mul_right (b^37*M^12) (Nat.pow_le_pow_left hb 3)
    linarith only [ht, hh, hg]
  · have small : 130^2*K*b^3*M ≤ m^2 :=
      le_trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_right (b^3)
        (Nat.mul_le_mul_right K (by decide : 130^2 ≤ 625000)))) h
    have h12 := Nat.pow_le_pow_left small 12
    have hh : K^12 ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 130^24*b^36*M^12 by positivity)
      linarith only [h12, ht]
    by_cases hk : 0 < K
    · exact (Nat.pow_le_pow_right hk (by decide : 6 ≤ 12)).trans hh
    · rw [show K = 0 by omega]
      simp

/-- Start at the estimates of §§1,2, with the linear test from §4 already
    selected and at least one nonintegral phase. The quadratic test is
    derived from the actual windows, including both floor and remainder. -/
theorem twoDigits (b M K y₀ : ℕ) (X S : Finset ℕ) (hb : 130^8 ≤ b)
    (hM : 1 ≤ M) (hk : 0 < K) (h : 625000*K*b^3*M ≤ X.card^2)
    (ht : X.card^24 ≤ 130^24*b^37*M^12) (hμ : X.card^3 ≤ 17^3*b^7)
    (hn : S.card ≤ b^2) (hx : ∀ x ∈ X, x < b^3) (hs : ∀ z ∈ S, M*z ≤ b^2)
    (A Q : ℤ) (hq : (M:ℤ)*Q = (b:ℤ)^3) (e : ℕ → ℤ)
    (hr : ∀ z ∈ S, (M:ℤ)*|A*z-Q*e z| ≤ (b:ℤ)*K)
    (hne : ∃ x ∈ S, 0 < x ∧ A*x-Q*e x ≠ 0)
    (eq : ∀ x ∈ X, ∀ u ∈ X, ∀ z ∈ S,
      window b (b^2) x (y₀+M*z) = window b (b^2) u (y₀+M*z)) :
    (X.card*S.card)^3 ≤ 1000^3*b^7 := by
  have hb' : 1 ≤ b := by omega
  obtain ⟨hm,hK⟩ := fromT hb hM ht h
  by_contra! big
  have hm' : 3 ≤ X.card := by
    by_contra! h'
    have hh := Nat.pow_le_pow_left (Nat.mul_le_mul (show X.card ≤ 2 by omega) hn) 3
    linarith only [big, hh, Nat.pow_le_pow_right hb' (by decide : 6 ≤ 7),
      Nat.one_le_pow 7 b hb']
  have hn' : 55 ≤ S.card := by
    by_contra! h'
    have hh := Nat.mul_le_mul hμ (Nat.pow_le_pow_left (show S.card ≤ 54 by omega) 3)
    linarith only [big, hh, Nat.one_le_pow 7 b hb']
  exact big.not_ge (repair b M K y₀ X S hb' hM hk hK hm hm' hn' hx hs A Q hq e hr hne eq)

#print axioms twoDigits
end Lumen.Grid
