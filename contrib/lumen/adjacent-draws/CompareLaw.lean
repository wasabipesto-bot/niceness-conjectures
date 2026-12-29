import Sharp

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R r m k r' m' k' n c c' j b : ℕ} [NeZero p] [NeZero R]

def amount (p R r m k c y n : ℕ) [NeZero p] [NeZero R] :=
  (paid p R r m k c y n (fun _ => 1)).re

/-- Express both sides of the comparison using a single proposal process. -/
theorem difference (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ) :
    amount p R r' m' k' c' y n - amount p R r m k c y (n+1) =
      live (low p R r m c y) (words p R r m c y) k n -
      live (low p R r m c y) (words p R r m c y) k (n+1) := by
  unfold amount
  rw [← prefix_law hc he (by omega : k+n ≤ m) hk'.le hi hi' y (fun _ => 1)
    (fun _ _ _ => rfl), actual_live (by omega : k+n ≤ m),
    actual_live (by omega : k+(n+1) ≤ m), Complex.ofReal_re, Complex.ofReal_re]

/-- Bound for each lower root with the mass and counts taken at its own depth j. -/
theorem conditional (hc : p.Coprime R) (he : r+k = r'+k') (hj : r+k = j)
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')])
    (hb : R^j*b ≡ 1 [MOD p^j]) (y : ℕ) :
    let d := rootPath p R j 0 b y
    let z := amount p R r' m' k' c' y n - amount p R r m k c y (n+1)
    0 ≤ z ∧ z ≤ mass d (2*j) ∧ (slack d (2*j) (n+1) → z = 0) := by
  dsimp only
  rw [difference hc he hk hk' hi hi' y]
  have hl := root_agree hc (show r+k = j+0 by omega) (by omega : k ≤ m)
    (le_refl 0) hi hb y
  rw [show 2*(r+k)=2*r+2*k by omega] at hl
  rw [show 2*j=2*r+2*k by omega, ← mass_eq hl]
  obtain ⟨ha,hu,hs⟩ := controlled hc (low p R r m c y) (words p R r m c y)
    (by omega : k+n < m)
  refine ⟨ha,hu,fun h => hs ?_⟩
  intro s
  change used (rootPath p R r m c y) _ _ + _ ≤ _
  rw [used_eq hl]
  exact h s

def projected (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] :=
  (drawn p R r m k c a₀ (fun _ _ => 1)).re

omit [NeZero p] [NeZero R] in
theorem average (hj : r+k = j) (hk : k+n = m) (p R c a₀ : ℕ) [NeZero p] [NeZero R] :
    projected p R r m k c a₀ =
      𝔼 h : Fin (p^(j-1)), amount p R r m k c (a₀+p*h.val) n := by
  unfold projected drawn
  rw [Complex.re_expect, ← hj, show m-k=n by omega]
  rfl

end Lumen.Adjacent
end
