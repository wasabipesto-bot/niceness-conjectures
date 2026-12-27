import GridRepair
import Mathlib.Algebra.GCDMonoid.Finset

/- Contributor: Lumen, model GPT-6
   Issue 189. Entry point on the original two sets, before removing
   the common divisor. No divisibility of B by M is assumed. -/
namespace Lumen.Grid
open Lumen.Windows

private theorem stripThree {G z : ℕ} (h : 0 < G) (hd : G ∣ 3*z) :
    G / G.gcd 3 ∣ z := by
  have hg := Nat.gcd_pos_of_pos_left 3 h
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left G 3), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right G 3)]
  exact hd

private theorem witness (b y₀ Δ : ℕ) (Y : Finset ℕ)
    (h : 0 < Δ * Nat.gcd (b^3) (Y.gcd (fun y => 3*(y-y₀))))
    (hl : Δ * Nat.gcd (b^3) (Y.gcd (fun y => 3*(y-y₀))) < b^3) :
    ∃ y ∈ Y, ¬ b^3 ∣ Δ*(3*(y-y₀)) := by
  by_contra! bad
  apply hl.not_ge
  apply Nat.le_of_dvd h
  rw [← Nat.gcd_mul_left, ← show normalize Δ = Δ by simp, ← Finset.gcd_mul_left]
  apply Nat.dvd_gcd (dvd_mul_left _ _)
  exact Finset.dvd_gcd (by simpa using bad)

/-- Conditional on the estimates of §§1–2 and the short triple output
    of §4 up to and including its near-integer test. -/
theorem columns (b y₀ Δ K : ℕ) (X Y : Finset ℕ) (hb : 130^8 ≤ b)
    (hx : ∀ x ∈ X, x < b^3) (hy : ∀ y ∈ Y, y₀ ≤ y ∧ y < b^2)
    (eq : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, window b (b^2) x y = window b (b^2) u y)
    (E : ℕ → ℤ)
    (hr : ∀ y ∈ Y, |3*(Δ:ℤ)*↑(y-y₀) - (b:ℤ)^3*E y| ≤ (b:ℤ)*K) :
    let G := Nat.gcd (b^3) (Y.gcd (fun y => 3*(y-y₀)))
    let M := G / G.gcd 3
    0 < Δ*G → Δ*G < b^3 → 0 < K → 625000*K*b^3*M ≤ X.card^2 →
    X.card^24 ≤ 130^24*b^37*M^12 → X.card^3 ≤ 17^3*b^7 →
    (X.card*Y.card)^3 ≤ 1000^3*b^7 := by
  intro G M hΔ hsmall hk hK ht hμ
  have hG : 0 < G := Nat.pos_of_mul_pos_left hΔ
  have hM : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd hG (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left 3 hG)
  have hd : M ∣ b^3 :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left G 3)).trans (Nat.gcd_dvd_left _ _)
  let Q := b^3/M
  have hq : (M:ℤ)*Q = (b:ℤ)^3 := by exact_mod_cast Nat.mul_div_cancel' hd
  let z := fun y => (y-y₀)/M
  let S := Y.image z
  have he (y : ℕ) (h : y ∈ Y) : M*z y = y-y₀ :=
    Nat.mul_div_cancel' (stripThree hG
      ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd h)))
  have back (y : ℕ) (h : y ∈ Y) : y₀+M*z y = y := by
    rw [he y h]; have := (hy y h).1; omega
  have hc : S.card = Y.card := by
    apply Finset.card_image_of_injOn
    intro x h y g hxy
    exact (back x h).symm.trans ((congrArg (fun i => y₀+M*i) hxy).trans (back y g))
  have hn : S.card ≤ b^2 := by
    rw [hc, ← Finset.card_range (b^2)]
    exact Finset.card_le_card (fun y h => Finset.mem_range.mpr (hy y h).2)
  let e := fun i => E (y₀+M*i)
  have identity (y : ℕ) (h : y ∈ Y) :
      (M:ℤ)*(3*(Δ:ℤ)*z y - Q*e (z y)) = 3*(Δ:ℤ)*↑(y-y₀) - (b:ℤ)^3*E y := by
    dsimp only [e]
    rw [back y h, ← he y h, Nat.cast_mul, ← hq]
    ring
  rw [← hc]
  refine twoDigits b M K y₀ X S hb hM hk hK ht hμ hn hx ?_ (3*Δ) Q hq e ?_ ?_ ?_
  · intro i hi
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp hi
    rw [he y h]; have := hy y h; omega
  · intro i hi
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp hi
    have hu := hr y h
    rw [← identity y h, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)] at hu
    exact hu
  · obtain ⟨y,h,nd⟩ := witness b y₀ Δ Y hΔ hsmall
    refine ⟨z y,Finset.mem_image_of_mem _ h,?_,?_⟩
    · by_contra! hz
      apply nd
      rw [← he y h, show z y = 0 by omega]
      simp
    · intro hz
      apply nd
      have hh := identity y h
      rw [hz, mul_zero] at hh
      apply Int.natCast_dvd_natCast.mp
      refine ⟨E y, ?_⟩
      push_cast
      linarith only [hh]
  · intro x h u g i hi
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp hi
    rw [back y k]
    exact eq x h u g y k

#print axioms columns
end Lumen.Grid
