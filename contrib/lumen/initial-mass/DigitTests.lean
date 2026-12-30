import LiftDigits

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent Lumen.Energy
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}

theorem first_pair (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i]) :
    legal (atDepth p R v 1 2) 2 := by
  let x := atDepth p R v 1 2
  have H (j : ℕ) (hj : j < 2) : 2^(2+j) ≡ (x j).val [MOD p] := by
    simpa [liftRoot, lowPart, Nat.mod_one, child, x] using new_digit hc hv 0 2 (0 : Fin p) hj
  have h₄ : ¬ 4 ≡ 0 [MOD p] :=
    fun he => hp.coprime_iff_not_dvd.mp (slopes hp h).2.1 (Nat.modEq_zero_iff_dvd.mp he)
  have h₈ : ¬ 8 ≡ 0 [MOD p] :=
    fun he => hp.coprime_iff_not_dvd.mp (slopes hp h).2.2.2 (Nat.modEq_zero_iff_dvd.mp he)
  have hs : 4 ≡ (x 0).val [MOD p] := H 0 (by decide)
  have ht : 8 ≡ (x 1).val [MOD p] := H 1 (by decide)
  change legal x (1+1)
  rw [legal_succ, legal_succ]
  refine ⟨⟨fun j hj => by omega, (fun e => h₄ (e ▸ hs : (4 ≡ (0 : Fin (p*R)).val [MOD p]))),
    fun j hj => by omega⟩, (fun e => h₈ (e ▸ ht : (8 ≡ (0 : Fin (p*R)).val [MOD p]))), ?_⟩
  intro j hj he
  rw [show j = 0 by omega] at he
  rw [he] at hs
  exact h₄ (Nat.ModEq.add_left_cancel' 4 (show 4+4 ≡ 4+0 [MOD p] from ht.trans hs.symm))

theorem injective_digit (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) (hj : j < 2) :
    Function.Injective (fun t => child p R v l y t (2*l+j)) := by
  intro a b he
  have h₁ := new_digit hc hv l y a hj
  have h₂ := new_digit hc hv l y b hj
  dsimp only at he
  rw [he] at h₁
  have H := h₁.trans h₂.symm
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · exact cancel hp (slopes hp h).2.1
      ((square hl hy a).symm.trans (H.trans (square hl hy b)))
  · exact cancel hp (slopes hp h).2.2.1
      ((cube hl hy a).symm.trans (H.trans (cube hl hy b)))

theorem diagonal (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) :
    #{t : Fin p | child p R v l y t (2*l) = child p R v l y t (2*l+1)} ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  apply cross hp h hl hy
  have hs (t : Fin p) := new_digit hc hv l y t (by decide : 0 < 2)
  have ht (t : Fin p) := new_digit hc hv l y t (by decide : 1 < 2)
  refine ((hs a).add (ht b)).trans (Nat.ModEq.trans ?_ ((hs b).add (ht a)).symm)
  simp only [Nat.add_zero,ha',hb']
  unfold Nat.ModEq
  congr 1
  ring

end Lumen.Start
end
