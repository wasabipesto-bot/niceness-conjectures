import TestsLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m k l c a₀ : ℕ} [NeZero p] [NeZero R]

abbrev Pay (p R r m : ℕ) := Lower p R r → Words p R m → ℂ

/-- Weighted expectation on the original uniform root. -/
def observed (p R r m c a₀ : ℕ) [NeZero p] [NeZero R] (F : Pay p R r m) :=
  𝔼 h : Fin (p^(r+m-1)),
    let y := a₀ + p*h.val
    let x := low p R r m c y
    let v := words p R r m c y
    (paired p R ∅ x (high p R m v) : ℂ) * F x v

/-- Weighted expectation on the shorter root, followed by the killed draw. -/
def drawn (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] (F : Pay p R r m) :=
  𝔼 h : Fin (p^(r+k-1)),
    let y := a₀ + p*h.val
    let x := low p R r m c y
    let v := words p R r m c y
    (mass (path x v) (2*r+2*k) : ℂ) * draw x (F x) (m-k) k v

def gap (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] (F : Pay p R r m) :=
  observed p R r m c a₀ F - drawn p R r m k c a₀ F

theorem identify_draw (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hk : k ≤ m) (hr : 1 ≤ r+k) (a₀ : ℕ) (F : Pay p R r m) :
    (𝔼 h : Fin (p^(r+m-1)),
      let y := a₀ + p*h.val
      let x := low p R r m c y
      let v := words p R r m c y
      𝔼 j : Lumen.Bins.Draw p m k,
        let z := step p R m k v j
        (paired p R ∅ x (high p R m z) : ℂ) * F x z) =
    drawn p R r m k c a₀ F := by
  let G : Pay p R r m := fun x v => (paired p R ∅ x (high p R m v) : ℂ) * F x v
  refine Eq.trans ?_ ((drop_lifts hc hi hk hr a₀ G).trans ?_)
  · apply expect_congr rfl
    intro i _
    rw [← univ_product_univ, expect_product]
    rfl
  · apply expect_congr rfl
    intro i _
    exact telescope _ _ _ (Nat.add_sub_of_le hk)

theorem fixed_gap (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hk : k ≤ m) (hr : 1 ≤ r+k) (a₀ : ℕ) (U : Finset (Letter p R)) (hU : 0 ∉ U) :
    gap p R r m k c a₀ (test U) = delta p R r m k c a₀ U := by
  unfold gap observed
  rw [← identify_draw hc hi hk hr, ← expect_sub_distrib]
  simp only [set_score U hU, delta]

theorem timed_gap {I : Type} {n : ℕ}
    (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hr : 1 ≤ r+(m-l)) (a₀ : ℕ) (U : Finset (Letter p R)) (hU : 0 ∉ U)
    (s : Finset I) (w : I → ℝ) (tuple : I → Fin n → Letter p R)
    (due : I → Fin n → ℕ) (t u : ℝ) :
    gap p R r m (m-l) c a₀ (exponentialTest U s w tuple due t u) =
      timed p R r m l c a₀ U s w tuple due t u := by
  unfold gap observed
  rw [← identify_draw hc hi (Nat.sub_le _ _) hr, ← expect_sub_distrib]
  simp only [exp_score U hU, timed]

end Lumen.Law
end
