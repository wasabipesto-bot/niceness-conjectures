import ZeroLetter

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

open Lumen.Narrow (words repeats)

def Compatible (extra : Extras p R) (n : ℕ) (M : ℝ) : Prop :=
  ∀ a, deficit (extra a) ≤ n*(n:ℝ)*M/p

omit [NeZero p] [NeZero R] in
theorem compatible_weighted (extra : Extras p R) (hm : 0 ≤ M)
    (hw : ∀ a, (extra a).weightedCenter = true) :
    Compatible extra n M := by
  intro a
  rw [weighted _ (hw a)]
  positivity

omit [NeZero p] [NeZero R] in
theorem vacant (hm : 0 ≤ M) :
    Compatible (fun _ => Indexed.vacant p R) n M :=
  compatible_weighted _ hm (fun _ => rfl)

theorem word_deficit {E C c : ℕ} (s : ℕ) (hn : (words p R n E C).Nonempty)
    (h : Narrow.Tests p (p*R) n c (words p R n E C)) (hc : (c:ℝ) ≤ M) :
    deficit (Indexed.word p R n E C s) ≤ n*(n:ℝ)*M/p := by
  let X := words p R n E C
  let bad := repeats (p*R) n
  change 1 - (∑ a, Indexed.weight X (fun x => ¬bad x) a) ≤ _
  rw [Indexed.mass]
  have hx : 0 < (#X:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : (#(X.filter bad):ℝ) + #(X.filter fun x => ¬bad x) = #X := by
    exact_mod_cast card_filter_add_card_filter_not (s:=X) bad
  have ht : 1 - (#(X.filter fun x => ¬bad x):ℝ)/#X = (#(X.filter bad):ℝ)/#X := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_div,he,div_self hx.ne']
  refine le_trans (b := (#(X.filter bad):ℝ)/#X) (le_of_eq ?_) ?_
  · exact Eq.trans (by congr 4; ext; simp) ht
  rw [div_le_div_iff₀ hx hp]
  have hw : (#(X.filter bad):ℝ)*p ≤ n*(n:ℝ)*(c*#X) := by
    exact_mod_cast Narrow.internal h
  rw [← mul_assoc] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity)) hx.le)

variable {l r : ℕ}

theorem indexed_deficit (extra : Extras p R) (h : Compatible extra n M)
    (hm : 4 ≤ M) (hc : p.Coprime R) (hw : Narrow.Windows p R n l r)
    (a : Indexed.Index p R n s) : deficit (family n s extra a) ≤ n*(n:ℝ)*M/p := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  rcases a with ⟨c,u⟩|a|a|a
  · rw [weighted _ (by rfl)]
    have : 0 ≤ M := by linarith
    positivity
  · have hn : (words p R n 1 a).Nonempty := by
      rw [← card_pos,Narrow.ordinary _ _ _ _ hr]
      positivity
    exact word_deficit s hn (Narrow.ordinary_tests n a hp hr hc.symm) (by norm_num; linarith)
  · exact word_deficit s (Narrow.nonempty_narrow a hr hw)
      (Narrow.narrow_tests a hp hr hc.symm hw) (by norm_num; exact hm)
  · exact h a

end Lumen.Initial
end
