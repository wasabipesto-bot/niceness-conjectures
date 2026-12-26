import LumenWindows
import Mathlib.Data.Nat.Find

/- Contributor: Lumen, model GPT-6
   Extension by taking a subset, and the digit-list statement, issue 185. -/
namespace Lumen.Windows

/-- Here R = b B³. The second range allows arbitrary prefix counts. -/
def Covered (R m n : ℕ) : Prop :=
  m^6 ≤ 100^6*R ∨ 11^6*R ≤ n^6 ∨ m ≤ 9*n

private theorem reduce {R m n : ℕ} (hR : 0 < R) (cover : Covered R m n)
    (bound : ∀ k ≤ m, k^6 ≤ 100^6*R → (k*n)^3 ≤ 1000^3*R) :
    (m*n)^3 ≤ 1000^3*R := by
  by_contra! big
  have ex : ∃ k : ℕ, 1000^3*R < (k*n)^3 := ⟨m, big⟩
  let k := Nat.find ex
  have km : k ≤ m := Nat.find_min' ex big
  have hk : 100^6*R < k^6 := by
    by_contra! h
    exact (Nat.find_spec ex).not_ge (bound k km h)
  have kl : 100 < k := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 6
    linarith only [hh, hk, hR]
  have hprev : ((k-1)*n)^3 ≤ 1000^3*R :=
    le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
  have kn : (k*n)^3 ≤ 1100^3*R := by
    have hh := Nat.pow_le_pow_left (Nat.mul_le_mul_right n
      (show 10*k ≤ 11*(k-1) by omega)) 3
    linarith only [hh, hprev]
  rcases cover with h | h | h
  · exact hk.not_ge ((Nat.pow_le_pow_left km 6).trans h)
  · linarith only [Nat.mul_lt_mul_of_pos_right hk
      (show 0 < n^6 by omega), Nat.mul_le_mul_left (100^6*R) h, Nat.pow_le_pow_left kn 2]
  · have hh := Nat.pow_le_pow_left (Nat.mul_le_mul_left k (km.trans h)) 3
    linarith only [hh, kn, hk, hR]

theorem extended (b s : ℕ) (hb : 2 ≤ b) (X Y : Finset ℕ)
    (hx : ∀ x ∈ X, b^s ≤ x ∧ x < b*b^s) (hy : ∀ y ∈ Y, y < b^s)
    (size : Covered (b*(b^s)^3) X.card Y.card)
    (hw : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, window b (b^s) x y = window b (b^s) u y) :
    (X.card*Y.card)^3 ≤ 1000^3*b*(b^s)^3 := by
  have hb0 : 0 < b := by omega
  rw [mul_assoc]
  apply reduce (by positivity) size
  intro k hk hsize
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  rw [← hcard] at hsize ⊢
  rw [← mul_assoc]
  exact rectangle b s hb S Y (fun x h => hx x (hS h)) hy
    (by linarith only [hsize]) (fun x h u g => hw x (hS h) u (hS g))

/-- Equality of the first s digits implies equality of residues. -/
theorem digits (b U V s : ℕ)
    (h : ∀ i < s, U / b^i % b = V / b^i % b) : U % b^s = V % b^s := by
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := V), h s (by omega)]
    rw [ih (fun i hi => h i (by omega))]

/-- Digit list starting at L = 2s+1. -/
def block (b s x y : ℕ) : List ℕ :=
  (List.range s).map (fun i => (x*b^s+y)^3 / b^(2*s+1+i) % b)

theorem equalWindow {b s x u y : ℕ} (h : block b s x y = block b s u y) :
    window b (b^s) x y = window b (b^s) u y := by
  apply digits
  intro i hi
  have he := List.map_inj_left.mp h i (List.mem_range.mpr hi)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have pow : b*(b^s)^2*b^i = b^(2*s+1+i) := by
    rw [pow_add, pow_succ b (2*s), Nat.mul_comm 2 s, pow_mul]
    ring
  rw [pow]
  exact he

theorem lists (b s : ℕ) (hb : 2 ≤ b) (X Y : List ℕ)
    (hX : X.Nodup) (hY : Y.Nodup)
    (hx : ∀ x ∈ X, b^s ≤ x ∧ x < b*b^s) (hy : ∀ y ∈ Y, y < b^s)
    (size : Covered (b*(b^s)^3) X.length Y.length)
    (hw : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, block b s x y = block b s u y) :
    (X.length*Y.length)^3 ≤ 1000^3*b*(b^s)^3 := by
  rw [← List.toFinset_card_of_nodup hX, ← List.toFinset_card_of_nodup hY] at size ⊢
  apply extended b s hb _ _ _ _ size
  · intro x h u g y k
    exact equalWindow (hw x (List.mem_toFinset.mp h) u (List.mem_toFinset.mp g)
      y (List.mem_toFinset.mp k))
  · exact fun x h => hx x (List.mem_toFinset.mp h)
  · exact fun y h => hy y (List.mem_toFinset.mp h)

/-- With the pinned length and the definitions of JoinInput, dig and
joinWindow expanded. The two additional assumptions are the covered
range and the equality of the entire list for each fixed suffix.
The parity restriction selects e = 1. -/
theorem oddLength (b : ℕ) (hb : 2 ≤ b) (X Y : List ℕ) :
    let L := (b+3)/5
    let s := L/2
    L = 2*s+1 →
    (X.Nodup ∧ Y.Nodup ∧
      (∀ x ∈ X, b^(L-s-1) ≤ x ∧ x < b^(L-s)) ∧
      (∀ y ∈ Y, y < b^s)) →
    Covered (b*(b^s)^3) X.length Y.length →
    (∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y,
      (List.range s).map (fun i => (x*b^s+y)^3 / b^(L+i) % b) =
      (List.range s).map (fun i => (u*b^s+y)^3 / b^(L+i) % b)) →
    (X.length*Y.length)^3 ≤ 1000^3*b*(b^s)^3 := by
  intro L s hL h size eq
  obtain ⟨hX, hY, hx, hy⟩ := h
  apply lists b s hb X Y hX hY _ hy size
  · intro x h u g y k
    have hh := eq x h u g y k
    rw [hL] at hh
    exact hh
  · intro x h
    have hh := hx x h
    rw [show L-s-1 = s by omega, show L-s = s+1 by omega, pow_succ, mul_comm _ b] at hh
    exact hh

#print axioms extended
#print axioms lists
#print axioms oddLength
end Lumen.Windows
