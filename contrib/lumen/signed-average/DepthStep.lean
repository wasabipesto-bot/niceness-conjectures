import SlotProof

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Average
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Real (exp)
open scoped BigOperators Classical

variable {p R i j k n m s r c c' c₀ a₀ : ℕ} [NeZero p] [NeZero R]
variable {t M K : ℝ}

open Lumen.Indexed (Extras family)

/-- (6) in lower-root coordinates. i is the shorter depth, j = i-n.
The three inverses are for depths i+1, i and j respectively. -/
def Step (Z : Tests p R n s) (i c c' c₀ a₀ N : ℕ) (t M : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ E^N ≤ 1 / (p:ℝ)^i ∧
    nu p R (i+1) c a₀ (potential Z (i+1) t) ≤
      nu p R i c' a₀ (potential Z i t) +
      Taylor.coeff n M / ((p:ℝ)*R) * nu p R (i-n) c₀ a₀ (integrand Z (i-n) t) + 2*E

theorem six {m' N : ℕ} (extra : Extras p R) (hc : p.Coprime R)
    (h : Conditions extra i n s t M) (hm : n+1 ≤ m) (hu : m ≤ i+1) (hu' : m' ≤ i)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hi' : R^i*c' ≡ 1 [MOD p^i])
    (hv : R^(i-n)*c₀ ≡ 1 [MOD p^(i-n)])
    (he : Estimate i m m' c c' a₀ N t (family n s extra)) :
    Step (family n s extra) i c c' c₀ a₀ N t M := by
  obtain ⟨E,hE,hN,hstep⟩ := he
  rw [original _ _ _ hc hu hi hi, original _ _ _ hc hu' hi' hi'] at hstep
  exact ⟨E,hE,hN,hstep.trans (add_le_add (add_le_add le_rfl
    (bound_T extra hc h hm hu hi hv a₀)) le_rfl)⟩

theorem fixed (extra : Extras p R) (u : ℕ) (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hs : s ≤ p*R) (hi : 2*(i+1) ≤ p*R) (hd : Depth p i) (h : Ready p 1 (9*(800+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (h₀ : R^(i-800)*c₀ ≡ 1 [MOD p^(i-800)]) (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100)
    (hz : Conditions extra i 800 s (temperature p (p*R) s u K) M) :
    Step (family 800 s extra) i c c' c₀ a₀ 1000 (temperature p (p*R) s u K) M := by
  have hi' : 160900 ≤ i := le_trans (by decide) (room (by decide) h hd).2
  exact six extra hc hz (by omega) (Nat.div_le_self _ _) (Nat.div_le_self _ _) hv hv' h₀
    (fixed_estimate hp hp' ha ha' hc hR hs hi hd h hv hv' hk hk' _ u)

theorem growing_step {A : ℕ} (extra : Extras p R) (u : ℕ) (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hs : s ≤ p*R) (hi : 2*(i+1) ≤ p*R) (hd : Depth p i)
    (h : Ready p (A+1) ((A+1)*(block A+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (h₀ : R^(i-block A)*c₀ ≡ 1 [MOD p^(i-block A)]) (hk : 0 ≤ K)
    (hk' : K ≤ Real.log p / 100) (hz : Conditions extra i (block A) s (temperature p (p*R) s u K) M) :
    Step (family (block A) s extra) i c c' c₀ a₀ (1000*(A+1))
      (temperature p (p*R) s u K) M := by
  have e := large (depth_succ hd) h (le_refl (block A+1))
  exact six extra hc hz (by omega) (Nat.div_le_self _ _) (Nat.div_le_self _ _) hv hv' h₀
    (variable_estimate hp hp' ha ha' hc hR hs hi hd h hv hv' hk hk' _ u)

end Lumen.Average
end
