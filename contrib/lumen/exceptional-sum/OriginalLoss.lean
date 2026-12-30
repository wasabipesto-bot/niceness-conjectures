import BinTail

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable {c c' : ℕ}

/-- No dependence on the width used by the mass comparison. -/
theorem total_eq (a₀ : ℕ) (hc : p.Coprime R) (hm : m ≤ j)
    (hi : R^j*c ≡ 1 [MOD p^j]) (hv : R^j*c' ≡ 1 [MOD p^j]) :
    originalMass p R (j-m) m c a₀ = nu p R j c' a₀ (fun _ => 1) := by
  unfold Adjacent.originalMass observed nu
  rw [Complex.re_expect, Nat.sub_add_cancel hm]
  apply expect_congr rfl
  intro a _
  let y := a₀+p*a.val
  let x := Bins.low p R (j-m) m c y
  let w := Energy.words p R (j-m) m c y
  have he : Adjacent.agree (path x w) (rootPath p R j 0 c' y) (2*j) :=
    lower_agree hc (Nat.sub_add_cancel hm) le_rfl (by rwa [Nat.sub_add_cancel hm]) hv y
  have hw := complete x w
  rw [← Nat.mul_add, Nat.sub_add_cancel hm] at hw
  change ((Bins.paired p R ∅ x (Bins.high p R m w) : ℂ) * 1).re = _
  rw [mul_one,Complex.ofReal_re, ← hw, mass_eq he, mul_one]

omit [NeZero p] [NeZero R] in
theorem small {a : ℕ} {E : ℝ} (hp : 2 ≤ p) (hr : 0 < R) (hR : R ≤ p^a)
    (hN : 0 < N) (hi : (a+3)*N ≤ i) (he : E^N ≤ 1/(p:ℝ)^i) :
    2*E ≤ 1/((p:ℝ)*(p*R)) := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p*R) := ⟨by positivity⟩
  have hr' : p*R ≤ p^(a+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hR
  simpa only [Nat.cast_mul] using Delayed.error hN (Delayed.enough hp hr' hi) he

variable (v : ℕ → ℕ) (a₀ : ℕ)

def total (p R : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ) (a₀ i : ℕ) :=
  nu p R i (v i) a₀ (fun _ => 1)

def Drop (p R : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ) (a₀ n i N : ℕ) :=
  ∃ E : ℝ, 0 ≤ E ∧ E^N ≤ 1/(p:ℝ)^i ∧
    total p R v a₀ i - exceptional p R (i-n) (v (i-n)) a₀ - 2*E ≤ total p R v a₀ (i+1)

theorem identify {l : ℕ} (hc : p.Coprime R) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hm : m ≤ i) (hl : l ≤ i+1)
    (h : ∃ E : ℝ, 0 ≤ E ∧ E^N ≤ 1/(p:ℝ)^i ∧
      originalMass p R (i-m) m (v i) a₀ - exceptional p R (i-n) (v (i-n)) a₀ - 2*E ≤
      originalMass p R (i+1-l) l (v (i+1)) a₀) :
    Drop p R v a₀ n i N := by
  rw [total_eq a₀ hc hm (hv _) (hv _), total_eq a₀ hc hl (hv _) (hv _)] at h
  exact h

end Lumen.Tail
end
