import Match

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Energy Lumen.Bins Lumen.Law
open scoped BigOperators Classical

variable {p R r m k r' m' k' n u v u' v' : ℕ} [NeZero p] [NeZero R]
variable {M : Type} [AddCommMonoid M] [Module ℚ≥0 M]

/-- Stop after exactly n pairs, keeping the endpoint for evaluation. -/
def roll (F : Words p R m → M) : ℕ → ℕ → Words p R m → M
  | 0, _, w => F w
  | n+1, k, w => 𝔼 a : Fin p, 𝔼 b : Fin p,
      roll F n (k+1) (turn w k a.val b.val)

def agree (d e : Path p R) (l : ℕ) := ∀ j < l, d j = e j

variable {x : Lower p R r} {x' : Lower p R r'}
variable {w : Words p R m} {w' : Words p R m'}

theorem longer (he : r+k = r'+k') (hk : k < m) (hk' : k' < m')
    (hd : agree (path x w) (path x' w') (2*(r+k)))
    {a b a' b' : ℕ} (ha : digit (shift w.1 k a) k = digit (shift w'.1 k' a') k')
    (hb : digit (shift w.2 k b) k = digit (shift w'.2 k' b') k') :
    agree (path x (turn w k a b)) (path x' (turn w' k' a' b')) (2*(r+(k+1))) := by
  intro j hj
  by_cases h : j < 2*r+2*k
  · rw [freeze _ _ hk.le a b _ h, freeze _ _ hk'.le a' b' _ (by omega)]
    exact hd j (by omega)
  by_cases ht : j = 2*r+2*k
  · rw [ht, Lumen.Law.square, show 2*r+2*k=2*r'+2*k' by omega, Lumen.Law.square]
    exact ha
  · rw [show j=2*r+2*k+1 by omega, cube, show 2*r+2*k+1=2*r'+2*k'+1 by omega, cube]
    exact hb

theorem couple (hc : p.Coprime R)
    (h₁ : Related r k u w.1 r' k' u' w'.1) (h₂ : Related r k v w.2 r' k' v' w'.2)
    (hd : agree (path x w) (path x' w') (2*(r+k)))
    (hk : k+n ≤ m) (hk' : k'+n ≤ m')
    (F : Words p R m → M) (G : Words p R m' → M)
    (hfg : ∀ z z', agree (path x z) (path x' z') (2*(r+k+n)) → F z = G z') :
    roll F n k w = roll G n k' w' := by
  induction n generalizing k k' w w' with
  | zero => exact hfg w w' hd
  | succ n ih =>
    have hl : k < m := by omega
    have hl' : k' < m' := by omega
    obtain ⟨e,he⟩ := permute hc hl hl' h₁
    obtain ⟨f,hf⟩ := permute hc hl hl' h₂
    rw [roll, roll]
    refine Fintype.expect_equiv e _ _ ?_
    intro a
    refine Fintype.expect_equiv f _ _ ?_
    intro b
    refine ih (keep h₁ hl hl' (he a)) (keep h₂ hl hl' (hf b))
      (longer h₁.depth hl hl' hd (he a) (hf b)) (by omega) (by omega) ?_
    rw [show r+(k+1)+n = r+k+(n+1) by omega]
    exact hfg

/-- The prefix weight in front of the killed draw equals the terminal
    weight inside the unweighted proposal average, also for early stopping. -/
theorem stopped (x : Lower p R r) (w : Words p R m) (hk : k+n ≤ m)
    (F : Words p R m → ℂ) :
    roll (fun z => (mass (path x z) (2*(r+k+n)) : ℂ) * F z) n k w =
    (mass (path x w) (2*r+2*k) : ℂ) * draw x F n k w := by
  induction n generalizing w k with
  | zero => rw [roll, draw, Nat.add_zero, mul_add]
  | succ n ih =>
    rw [roll, draw, mul_expect, show r+k+(n+1) = r+(k+1)+n by omega]
    apply expect_congr rfl
    intro a _
    rw [mul_expect]
    apply expect_congr rfl
    intro b _
    rw [ih _ (by omega : k+1+n ≤ m), pair_mass x w (by omega : k < m), Complex.ofReal_mul,
      mul_assoc]

end Lumen.Adjacent
end
