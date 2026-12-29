import Discrepancy
import RatesLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R r m k r' m' k' n c c' j b : ℕ} [NeZero p] [NeZero R]

theorem loss (hc : p.Coprime R) (he : r+k = r'+k') (hj : r+k = j)
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')])
    (hb : R^j*b ≡ 1 [MOD p^j]) (hl : 3/4 ≤ density p R j)
    (hn : 20*(n+1) ≤ p) (a₀ : ℕ) :
    let z := projected p R r' m' k' c' a₀ - projected p R r m k c a₀
    0 ≤ z ∧ z ≤ exceptional p R j b a₀ := by
  dsimp only
  rw [average (he.symm.trans hj) hk', average hj (show k+(n+1)=m by omega), ← expect_sub_distrib]
  constructor
  · exact expect_nonneg fun _ _ => (conditional hc he hj hk hk' hi hi' hb _).1
  · apply expect_le_expect
    intro h _
    let d := rootPath p R j 0 b (a₀+p*h.val)
    obtain ⟨_,hu,hs⟩ := conditional hc he hj hk hk' hi hi' hb (a₀+p*h.val)
    by_cases hbad : bad d j
    · rw [ite_eq_left hbad]
      exact hu
    · rw [ite_eq_right hbad]
      by_cases hd : legal d (2*j)
      · exact le_of_eq (hs (enough d hd hl hn hbad))
      · have hz : mass d (2*j) = 0 := by simp [mass,hd]
        exact hu.trans hz.le

/-- Original weighted measure of the constant payoff. -/
def originalMass (p R r m c a₀ : ℕ) [NeZero p] [NeZero R] :=
  (observed p R r m c a₀ (fun _ _ => 1)).re

def errorSize (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] :=
  ‖gap p R r m k c a₀ (test ∅)‖

theorem absolute (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] :
    |originalMass p R r m c a₀ - projected p R r m k c a₀| ≤ errorSize p R r m k c a₀ := by
  have he : (test ∅ : Pay p R r m) = (fun _ _ => 1) := by funext x v; simp [test]
  rw [errorSize, he, gap, originalMass, projected, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem observed_loss (hc : p.Coprime R) (he : r+k = r'+k') (hj : r+k = j)
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')])
    (hb : R^j*b ≡ 1 [MOD p^j]) (hl : 3/4 ≤ density p R j)
    (hn : 20*(n+1) ≤ p) (a₀ : ℕ) :
    originalMass p R r' m' c' a₀ - exceptional p R j b a₀ -
      (errorSize p R r' m' k' c' a₀ + errorSize p R r m k c a₀) ≤
      originalMass p R r m c a₀ := by
  linarith [(loss hc he hj hk hk' hi hi' hb hl hn a₀).2,
    (abs_le.mp (absolute p R r m k c a₀)).1,
    (abs_le.mp (absolute p R r' m' k' c' a₀)).2]

/-- Work at depths q and q+1 with possibly different widths. -/
theorem depth_step {q M L E a₀ : ℕ} (hc : p.Coprime R) (hn : 20*(n+1) ≤ p)
    (hl : 3/4 ≤ density p R (q-n)) (hm : n ≤ M) (hm' : M ≤ q)
    (hL : n+1 ≤ L) (hL' : L ≤ q+1)
    (hi : R^(q+1)*c ≡ 1 [MOD p^(q+1)]) (hi' : R^q*c' ≡ 1 [MOD p^q])
    (hb : R^(q-n)*b ≡ 1 [MOD p^(q-n)])
    (hs : errorSize p R (q-M) M (M-n) c' a₀ ^ E ≤ 1 / (p:ℝ)^q)
    (ht : errorSize p R (q+1-L) L (L-(n+1)) c a₀ ^ E ≤ 1 / (p:ℝ)^(q+1)) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε^E ≤ 1/(p:ℝ)^q ∧
      originalMass p R (q-M) M c' a₀ - exceptional p R (q-n) b a₀ - 2*ε ≤
      originalMass p R (q+1-L) L c a₀ := by
  have h := observed_loss hc (show q+1-L+(L-(n+1))=q-M+(M-n) by omega)
    (show q+1-L+(L-(n+1))=q-n by omega) (show L-(n+1)+n+1=L by omega)
    (show M-n+n=M by omega) (c:=c) (c':=c') (by rwa [Nat.sub_add_cancel hL'])
    (by rwa [Nat.sub_add_cancel hm']) hb hl hn a₀
  let x := errorSize p R (q-M) M (M-n) c' a₀
  let y := errorSize p R (q+1-L) L (L-(n+1)) c a₀
  change _ - _ - (x+y) ≤ _ at h
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (NeZero.pos p : 1 ≤ p)
  have ht' : y^E ≤ 1 / (p:ℝ)^q :=
    ht.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by omega)))
  refine ⟨max x y, le_max_of_le_left (norm_nonneg _), ?_, ?_⟩
  · rcases le_total x y with hxy|hyx
    · rwa [max_eq_right hxy]
    · rw [max_eq_left hyx]
      exact hs
  · linarith [le_max_left x y, le_max_right x y]

theorem fixed_step {q a₀ : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hn : 20*801 ≤ p) (hl : 3/4 ≤ density p R (q-800)) (hd : 160900 ≤ q)
    (hi : R^(q+1)*c ≡ 1 [MOD p^(q+1)]) (hi' : R^q*c' ≡ 1 [MOD p^q])
    (hb : R^(q-800)*b ≡ 1 [MOD p^(q-800)]) (hs : 100^(2000*1) ≤ p^3) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε^1000 ≤ 1/(p:ℝ)^q ∧
      originalMass p R (q-q/100) (q/100) c' a₀ - exceptional p R (q-800) b a₀ - 2*ε ≤
      originalMass p R (q+1-(q+1)/100) ((q+1)/100) c a₀ := by
  refine depth_step (n:=800) hc hn hl (by omega) (by omega) (by omega) (by omega) hi hi' hb ?_ ?_
  · exact fixed400 (l:=800) hp hp' ha ha' hc hR (by decide) (by decide) hd hi' ∅ (by simp) hs
  · exact fixed400 (l:=801) hp hp' ha ha' hc hR (by decide) (by decide) (by omega) hi ∅ (by simp) hs

theorem variable_step {q A M L a₀ : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hn : 20*(n+1) ≤ p) (hl : 3/4 ≤ density p R (q-n)) (hn' : 1 ≤ n)
    (hm : M = q/(100*(A+1))) (hL : L = (q+1)/(100*(A+1)))
    (hd : 2*n+7 ≤ M) (hd' : 2*(n+1)+7 ≤ L)
    (hi : R^(q+1)*c ≡ 1 [MOD p^(q+1)]) (hi' : R^q*c' ≡ 1 [MOD p^q])
    (hb : R^(q-n)*b ≡ 1 [MOD p^(q-n)]) (hs : 100^(2000*(A+1)) ≤ p^3) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε^(1000*(A+1)) ≤ 1/(p:ℝ)^q ∧
      originalMass p R (q-M) M c' a₀ - exceptional p R (q-n) b a₀ - 2*ε ≤
      originalMass p R (q+1-L) L c a₀ := by
  refine depth_step hc hn hl (by omega) (by rw [hm]; exact Nat.div_le_self _ _)
    (by omega) (by rw [hL]; exact Nat.div_le_self _ _) hi hi' hb ?_ ?_
  · exact fixedA hp hp' ha ha' hc hR hm hn' hd hi' ∅ (by simp) hs
  · exact fixedA hp hp' ha ha' hc hR hL (by omega) hd' hi ∅ (by simp) hs

end Lumen.Adjacent
end
