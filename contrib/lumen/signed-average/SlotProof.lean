import SumSlots
import IndexedDrift
import RootBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Average
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Real (exp)
open scoped BigOperators Classical

variable {p R i j k n m s r c c' c₀ a₀ : ℕ} [NeZero p] [NeZero R]
variable {t M K : ℝ}

open Lumen.Indexed (Extras family discrepancy)

/-- Size and deadline conditions independent of the choice of projection widths. -/
structure Conditions (extra : Extras p R) (i n s : ℕ) (t M : ℝ) : Prop where
  windows : ∃ l u, Narrow.Windows p R n l u
  length : 1 ≤ n
  budget : 20*(2*(n+1)) ≤ 3*p
  depth : 8*(i-n) ≤ p*R
  live : i < s
  size : 4 ≤ M
  more : ∀ a, Indexed.Ready (extra a) n i M
  small : Taylor.Small p n t M

theorem local_bound (extra : Extras p R) (hc : p.Coprime R)
    (h : Conditions extra i n s t M) (hm : n+1 ≤ m) (hu : m ≤ i+1) (c : ℕ) :
    PerSlot (family n s extra) i m c t (Taylor.coeff n M) := by
  unfold PerSlot
  intro r k y a d
  have hj : r+k = i-n := by unfold r k; omega
  have he : r+k+n = i := by omega
  have hk : k+(n+1) ≤ m := by unfold k; omega
  obtain ⟨l,u,hw⟩ := h.windows
  have hb := h.budget
  have hd := h.depth
  have hr : p ≤ p*R := Nat.le_mul_of_pos_right p (NeZero.pos R)
  have hs := Indexed.inputs extra hc hw h.length h.live h.size h.more a.2
  let D := discrepancy (family n s extra) (r+k) d
  refine (le_abs_self _).trans (Taylor.slot_bound (D := D) _ r m k n c y a.1 hk hc
    (by omega) (Indexed.radix hw) hs.charge hs.size (by omega) h.small ?_)
  intro _ hW hD
  have hl : legal d (2*(r+k)) := by
    by_contra hbad
    rw [Nat.mul_add] at hbad
    exact hW.ne' (by change mass d _ = 0; simp [mass,hbad])
  have hj' : r+k ≤ s := by have := h.live; omega
  have hd' : discrepancy (family n s extra) (r+k) d ≤ D := le_rfl
  exact ⟨⟨l,u,hw⟩, Indexed.balance extra hj' hl (Indexed.depth.mpr (by omega)) hb hD.le hd',
    Indexed.word_tests extra hj' hd', hs.separate, he.symm ▸ hs.deadlines,
    (Indexed.bound_iff _).mp hd' a.2⟩

/-- Bound on the actual T of C4.52 for the indexed tests. -/
theorem bound_T (extra : Extras p R) (hc : p.Coprime R) (h : Conditions extra i n s t M)
    (hm : n+1 ≤ m) (hu : m ≤ i+1) (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)])
    (hv : R^(i-n)*c₀ ≡ 1 [MOD p^(i-n)]) (a₀ : ℕ) :
    let Z := family n s extra
    changes i m c a₀ t Z ≤
      Taylor.coeff n M / ((p:ℝ)*R) * nu p R (i-n) c₀ a₀ (integrand Z (i-n) t) :=
  sum_changes _ hc hm hu hi hv (local_bound extra hc h hm hu c) a₀

end Lumen.Average
end
