import BadChildren

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent Lumen.Energy
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}

def bad (x : Path p R) (i : ℕ) : ℝ := if ¬ legal x (2*i) then 1 else 0

def failure (p R : ℕ) [NeZero p] [NeZero R] (v : ℕ → ℕ) (i : ℕ) :=
  𝔼 a : Fin (p^(i-1)), bad (atDepth p R v i (2+p*a.val)) i

theorem conditional (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) :
    (𝔼 t : Fin p, bad (child p R v l y t) (l+1)) ≤
      bad (atDepth p R v l y) l + (4*(l:ℝ)+3)/p := by
  by_cases hx : legal (atDepth p R v l y) (2*l)
  · unfold bad
    rw [ite_eq_right (not_not.mpr hx),zero_add,expect_eq_sum_div_card,sum_boole,card_univ,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast rejected hp h hc hv hl hy hx
  · have hh : bad (atDepth p R v l y) l = 1 := ite_eq_left hx
    rw [hh]
    refine le_trans (b := (𝔼 _t : Fin p, (1:ℝ))) (expect_le_expect (fun _ _ => ?_)) ?_
    · unfold bad
      split <;> norm_num
    · rw [expect_const univ_nonempty]
      exact le_add_of_nonneg_right (by positivity)

theorem split_root (p : ℕ) [NeZero p] (hl : 1 ≤ l) (F : ℕ → ℝ) :
    (𝔼 a : Fin (p^(l+1-1)), F (2+p*a.val)) =
    𝔼 a : Fin (p^(l-1)), 𝔼 t : Fin p, F (liftRoot p l (2+p*a.val) t.val) := by
  have he : p^(l-1)*p = p^(l+1-1) := by rw [← pow_succ]; congr 1; omega
  rw [← Energy.radix he (Nat.pow_pos (NeZero.pos p)) (fun z => F (2+p*z))]
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro t _
  have hu : p*p^(l-1) = p^l := by rw [mul_comm,he, Nat.add_sub_cancel]
  rw [mul_add,← mul_assoc p,hu,← add_assoc]
  rfl

theorem increment (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 1 ≤ l) :
    failure p R v (l+1) ≤ failure p R v l + (4*(l:ℝ)+3)/p := by
  unfold failure
  rw [split_root p hl (fun z => bad (atDepth p R v (l+1) z) (l+1))]
  refine le_trans (b := 𝔼 a : Fin (p^(l-1)),
    (bad (atDepth p R v l (2+p*a.val)) l + (4*(l:ℝ)+3)/p)) ?_ ?_
  · apply expect_le_expect
    intro a _
    exact conditional hp h hc hv hl (y := 2+p*a.val) (Nat.add_mul_mod_self_left 2 p a.val)
  · rw [expect_add_distrib,expect_const univ_nonempty]

def loss (p i : ℕ) : ℝ := ((i:ℝ)-1)*(2*i+3)/p

theorem failures (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hi : 1 ≤ i) : failure p R v i ≤ loss p i := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp [failure,bad,first_pair hp h hc hv,loss]
  | succ l hl ih =>
    refine (increment hp h hc hv hl).trans ((add_le_add_left ih _).trans ?_)
    unfold loss
    push_cast
    exact le_of_eq (by ring)

end Lumen.Start
end
