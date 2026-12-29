import OneLetter

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]

omit [NeZero p] in
theorem next_count (d : Path p R) (n : ℕ) (s : Fin R) :
    used d (n+1) s = used d n s + if offset p R (d n) = s then 1 else 0 := by
  unfold used
  rw [sum_range_succ]

def bin (w : DigitWord p R m) (k : ℕ) := offset p R (digit w k)

def allowed (x : Lower p R r) (w : Words p R m) (k : ℕ) :=
  used (path x w) (2*r+2*k) (bin w.1 k) < p/2 ∧
  used (path x w) (2*r+2*k) (bin w.2 k) + (if bin w.1 k = bin w.2 k then 1 else 0) < p/2

theorem after_square (x : Lower p R r) (w : Words p R m) (hk : k < m) (a : ℕ) (s : Fin R) :
    used (path x (turn w k a 0)) (2*r+2*k+1) s =
      used (path x w) (2*r+2*k) s + if bin w.1 k = s then 1 else 0 := by
  rw [next_count, used_eq (freeze x w hk.le a 0), square]
  change _ + (if offset p R (digit (shift w.1 k a) k) = s then _ else _) = _
  rw [same_bin _ hk]
  rfl

theorem last_slot (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k < m) (a : Fin p) :
    (𝔼 b : Fin p, mass (path x (turn w k a.val b.val)) (2*r+2*k+1+1)) =
      if used (path x w) (2*r+2*k) (bin w.2 k) +
        (if bin w.1 k = bin w.2 k then 1 else 0) < p/2
      then mass (path x (turn w k a.val 0)) (2*r+2*k+1) else 0 := by
  rw [← after_square x w hk a.val (bin w.2 k)]
  refine one_letter hc (path x (turn w k a.val 0)) _ w.2 hk
    (fun b => path x (turn w k a.val b.val)) ?_ ?_
  · intro b j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [freeze _ _ hk.le _ _ _ h, freeze _ _ hk.le _ _ _ h]
    · rw [h, square, square]
      rfl
  · intro b
    rw [cube]
    rfl

/-- The two offsets, including their possible equality, decide whether
    the pair loses all its input mass or exactly preserves it. -/
theorem both (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m) (hk : k < m) :
    (𝔼 a : Fin p, 𝔼 b : Fin p, mass (path x (turn w k a.val b.val)) (2*r+2*(k+1))) =
    if allowed x w k then mass (path x w) (2*r+2*k) else 0 := by
  have h1 : (𝔼 a : Fin p, mass (path x (turn w k a.val 0)) (2*r+2*k+1)) =
      if used (path x w) (2*r+2*k) (bin w.1 k) < p/2 then mass (path x w) (2*r+2*k) else 0 := by
    refine one_letter hc (path x w) _ w.1 hk (fun a => path x (turn w k a.val 0))
      (fun a => freeze x w hk.le a.val 0) ?_
    intro a
    rw [square]
    rfl
  rw [show 2*r+2*(k+1)=2*r+2*k+1+1 by omega]
  simp_rw [last_slot hc x w hk]
  unfold allowed
  by_cases h2 : used (path x w) (2*r+2*k) (bin w.2 k) +
      (if bin w.1 k = bin w.2 k then 1 else 0) < p/2
  · simpa only [h2, ite_true, and_true] using h1
  · simp [h2]

end Lumen.Adjacent
end
