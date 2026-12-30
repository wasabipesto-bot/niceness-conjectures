import EarlyMass

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}
open Lumen.Tail (total)
open Lumen.Initial (firstDepth)
open Real (exp log)
variable {s n a : ℕ}

omit [NeZero p] in
theorem threshold (hn : 1 ≤ n) (h : Taylor.coeff n 4 ≤ log p/100) :
    160 ≤ log p := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := one_le_pow₀ hx (n := 3)
  linarith only [Initial.coeff_lower n,he,h]

theorem room (hi : i ≤ d) :
    loss p i + 1/(4*(p:ℝ)) ≤ 3*(d:ℝ)^2/p := by
  have hx : (i:ℝ) ≤ d := by exact_mod_cast hi
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold loss
  field_simp
  nlinarith [sq_nonneg ((i:ℝ)-1)]

theorem uniform (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 160 ≤ log p) (hi : 1 ≤ s)
    (ht : firstDepth p ≤ s →
      total p R v 2 (firstDepth p) - 1/(4*(p:ℝ)) ≤ total p R v 2 s) :
    1 - 3*(firstDepth p:ℝ)^2/p ≤ total p R v 2 s := by
  obtain ⟨hd,_⟩ := Initial.scale hl (Initial.first p).2
  rcases le_total s (firstDepth p) with hs | hs
  · have H := (early hp h hc hv hi (by omega)).1
    have hu := room (p:=p) hs
    linarith only [H,hu,show 0 ≤ 1/(4*(p:ℝ)) by positivity]
  · have H := (early hp h hc hv (Initial.first_pos p) hd).1
    linarith only [H,ht hs,room (p:=p) (le_refl (firstDepth p))]

theorem bounds (hl : 160 ≤ log p)
    (hu : 1 - 3*(firstDepth p:ℝ)^2/p ≤ total p R v 2 s) :
    5/8 ≤ total p R v 2 s ∧ 1 - 12*exp (-(log p/5)) ≤ total p R v 2 s := by
  have hs := (Initial.first p).2
  constructor
  · have h := (Initial.scale hl hs).2
    rw [mul_div_assoc] at h hu
    linarith only [hu,h]
  · have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
    have hx := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hs 2
    have he : (exp (2*log p/5))^2 = exp (-(log p/5))*p := by
      rw [sq,← Real.exp_add,show 2*log p/5+2*log p/5 = -(log p/5)+log p by ring,
        Real.exp_add,Real.exp_log hp]
    refine le_trans (sub_le_sub_left ((div_le_iff₀ hp).mpr ?_) 1) hu
    rw [mul_pow,he] at hx
    linarith only [hx]

theorem fixed (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hR : R^2 ≤ p^15) (hk : Taylor.coeff 800 4 ≤ log p/100)
    (hi : 1 ≤ s) (hs : 8*s ≤ p*R) :
    5/8 ≤ total p R v 2 s ∧ 1 - 12*exp (-(log p/5)) ≤ total p R v 2 s := by
  have hl := threshold (by decide) hk
  apply bounds hl
  exact uniform hp h hc hv hl hi
    (Initial.fixed v hp (slopes hp h).1.symm (by omega) hc hR hv hk hs)

theorem growing (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hR : R ≤ p^a) (hk : Taylor.coeff (Family.block a) 4 ≤ log p/100)
    (hi : 1 ≤ s) (hs : 8*s ≤ p*R) :
    5/8 ≤ total p R v 2 s ∧ 1 - 12*exp (-(log p/5)) ≤ total p R v 2 s := by
  have hl := threshold (by unfold Family.block; omega) hk
  apply bounds hl
  exact uniform hp h hc hv hl hi
    (Initial.growing v hp (slopes hp h).1.symm (by omega) hc hR hv hk hs)

end Lumen.Start
end
