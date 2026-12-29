import Survival
import Shared

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R r m k n c y : ℕ} [NeZero p] [NeZero R]

/-- The loss on appending one pair is exactly the mass of histories
    that cannot accept that pair. -/
theorem exit_mass (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m) (hk : k+n < m) :
    live x w k n - live x w k (n+1) =
      roll (fun z => if allowed x z (k+n) then 0 else mass (path x z) (2*r+2*(k+n))) n k w := by
  induction n generalizing w k with
  | zero =>
    change mass (path x w) (2*r+2*k) - (𝔼 a : Fin p, 𝔼 b : Fin p,
      mass (path x (turn w k a.val b.val)) (2*r+2*(k+1))) =
        if allowed x w k then 0 else mass (path x w) (2*r+2*k)
    rw [both hc x w (show k < m from hk)]
    split <;> simp
  | succ n ih =>
    rw [live_step x w k (n+1), live_step x w k n, ← expect_sub_distrib, roll]
    apply expect_congr rfl
    intro a _
    rw [← expect_sub_distrib]
    apply expect_congr rfl
    intro b _
    rw [show k+(n+1) = k+1+n by omega]
    exact ih _ (by omega)

omit [NeZero p] [NeZero R] in
theorem roll_real (F : Words p R m → ℝ) (k n : ℕ) (w : Words p R m) :
    ((roll F n k w : ℝ) : ℂ) = roll (fun z => (F z : ℂ)) n k w := by
  induction n generalizing w k with
  | zero => rfl
  | succ n ih => simp only [roll, Complex.ofReal_expect, ih]

theorem actual_live (hk : k+n ≤ m) :
    paid p R r m k c y n (fun _ => 1) =
      (live (low p R r m c y) (words p R r m c y) k n : ℂ) := by
  unfold paid rootPath live
  rw [← stopped _ _ hk, roll_real, show 2*(r+k+n) = 2*r+2*(k+n) by omega]
  simp only [mul_one]

theorem controlled (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n < m) :
    0 ≤ live x w k n - live x w k (n+1) ∧
    live x w k n - live x w k (n+1) ≤ mass (path x w) (2*r+2*k) ∧
    (slack (path x w) (2*r+2*k) (n+1) → live x w k n - live x w k (n+1) = 0) := by
  have he := live_decr hc x w hk
  have hs := live_le hc x w hk.le
  refine ⟨sub_nonneg.mpr he, (sub_le_self _ (live_nonneg _ _ _ _)).trans hs, ?_⟩
  intro h
  have ha := live_eq hc x w (by omega : k+(n+1) ≤ m) h
  linarith

end Lumen.Adjacent
end
