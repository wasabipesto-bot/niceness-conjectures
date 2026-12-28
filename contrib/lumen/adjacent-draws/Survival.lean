import Both

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]

def live (x : Lower p R r) (w : Words p R m) (k n : ℕ) :=
  roll (fun z => mass (path x z) (2*r+2*(k+n))) n k w

def slack (d : Path p R) (j n : ℕ) := ∀ s, used d j s + 2*n ≤ p/2

theorem slack_after (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ)
    (hs : slack (path x w) (2*r+2*k) (n+1)) :
    slack (path x (turn w k a b)) (2*r+2*(k+1)) n := by
  intro s
  have := hs s
  rw [show 2*r+2*(k+1) = 2*r+2*k+1+1 by omega, next_count, next_count,
    used_eq (freeze x w hk.le a b)]
  split_ifs <;> omega

theorem live_step (x : Lower p R r) (w : Words p R m) (k n : ℕ) :
    live x w k (n+1) = 𝔼 a : Fin p, 𝔼 b : Fin p,
      live x (turn w k a.val b.val) (k+1) n := by
  unfold live
  rw [roll, show k+(n+1)=k+1+n by omega]

theorem live_nonneg (x : Lower p R r) (w : Words p R m) (k n : ℕ) : 0 ≤ live x w k n := by
  induction n generalizing k w with
  | zero => exact nonneg _ _
  | succ n ih =>
    rw [live_step]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => ih _ _

theorem live_decr (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n < m) : live x w k (n+1) ≤ live x w k n := by
  induction n generalizing k w with
  | zero =>
    change (𝔼 a : Fin p, 𝔼 b : Fin p, mass (path x (turn w k a.val b.val))
      (2*r+2*(k+1))) ≤ mass (path x w) (2*r+2*k)
    rw [both hc x w (show k < m from hk)]
    split
    · exact le_rfl
    · exact nonneg _ _
  | succ n ih =>
    rw [live_step, live_step x w k n]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => ih _ (by omega : k+1+n < m)

theorem live_le (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n ≤ m) : live x w k n ≤ mass (path x w) (2*r+2*k) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (live_decr hc x w (by omega : k+n < m)).trans (ih (by omega))

theorem live_eq (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n ≤ m) (hs : slack (path x w) (2*r+2*k) n) :
    live x w k n = mass (path x w) (2*r+2*k) := by
  induction n generalizing k w with
  | zero => rfl
  | succ n ih =>
    have ht : k < m := by omega
    have ha : allowed x w k := by
      have h₁ := hs (bin w.1 k)
      have h₂ := hs (bin w.2 k)
      unfold allowed
      split <;> omega
    rw [live_step]
    refine Eq.trans ?_ ((both hc x w ht).trans (ite_eq_left ha))
    apply expect_congr rfl
    intro a _
    apply expect_congr rfl
    intro b _
    exact ih _ (by omega : k+1+n ≤ m) (slack_after x w ht a.val b.val hs)

end Lumen.Adjacent
end
