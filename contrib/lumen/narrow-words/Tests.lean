import Estimates

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

/-- Subsets allow later deletions without renormalising. -/
structure Tests (p b n C : ℕ) (W : Finset ℕ) : Prop where
  atom : ∀ j < n, ∀ z : ℕ, ∀ S ⊆ W,
    (∀ x ∈ S, digit b j x = z) → #S*p ≤ C*#W
  collision : ∀ i j : ℕ, i < j → j < n → ∀ S ⊆ W,
    (∀ x ∈ S, digit b i x = digit b j x) → #S*p ≤ C*#W

theorem ordinary_tests {p R : ℕ} (n a : ℕ) (hp : 0 < p) (hr : 0 < R) (hc : R.Coprime p) :
    Tests p (p*R) n 1 (words p R n 1 a) := by
  constructor
  · intro j hj z S hs h
    rw [one_mul]
    exact ordinary_count hp hr hc hj hs fun x hx y hy _ => (h x hx).trans (h y hy).symm
  · intro i j hi hj S hs h
    rw [one_mul]
    exact ordinary_count hp hr hc hj hs fun x hx y hy e => by
      rw [← h x hx, ← h y hy, earlier hi e]

theorem narrow_tests {p R n k t : ℕ} (a : ℕ) (hp : 0 < p) (hr : 0 < R)
    (hc : R.Coprime p) (hw : Windows p R n k t) :
    Tests p (p*R) n 4 (words p R n R a) := by
  let M := R^n*R
  let W := words p R n R a
  have hm : 0 < M := by unfold M; positivity
  have hb : 0 < p*R := by positivity
  have hcp : M.Coprime p := (hc.pow_left n).mul_left hc
  have hd : ∀ u ≤ n, R^u ∣ M := fun u h => dvd_mul_of_dvd_left (pow_dvd_pow R h) R
  have low : ∀ j < n-k, ∀ S ⊆ W, (∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD (p*R)^j] →
      digit (p*R) j x = digit (p*R) j y) → #S*p ≤ 4*#W := by
    intro j hj S hs hf
    apply low_count hp hm hcp (hd j (by omega)) _ hw.enough hs hf
    exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp hj)).trans hw.low
  have top : ∀ j < n, n-t ≤ j → ∀ S ⊆ W, (∀ x ∈ S, ∀ y ∈ S,
      x/(p*R)^(j+1) = y/(p*R)^(j+1) → digit (p*R) j x = digit (p*R) j y) →
      #S*p ≤ 4*#W := by
    intro j hj ht S hs hf
    apply (Nat.mul_le_mul_left #S (Nat.le_mul_of_pos_right p hr)).trans
    apply top_count hb hm (by decide : 0 < 1) (by simp) hj _ hw.enough hs
      (fun x hx y hy _ => hf x hx y hy)
    rw [mul_one]
    exact hw.top.trans (Nat.pow_le_pow_right hb ht)
  have cross : ∀ j < n, n-k ≤ j → ∀ S ⊆ W, (∀ x ∈ S, ∀ y ∈ S,
      x ≡ y [MOD (p*R)^(n-t)] → digit (p*R) j x = digit (p*R) j y) →
      #S*p ≤ 4*#W := by
    intro j hj hk S hs hf
    apply (Nat.mul_le_mul_left #S (Nat.le_mul_of_pos_right p hr)).trans
    apply top_count hb hm (by positivity : 0 < p^(n-t)) (hcp.pow_right _) hj
      (hw.cross.trans (Nat.pow_le_pow_right hb hk)) hw.enough hs
    intro x hx y hy e _
    have hxy := (mem_band.mp (hs hx)).2.trans (mem_band.mp (hs hy)).2.symm
    exact hf x hx y hy (expand hcp (hd _ (Nat.sub_le n t)) hxy e)
  constructor
  · intro j hj z S hs h
    by_cases l : j < n-k
    · exact low j l S hs fun x hx y hy _ => (h x hx).trans (h y hy).symm
    · exact cross j hj (by omega) S hs fun x hx y hy _ => (h x hx).trans (h y hy).symm
  · intro i j hi hj S hs h
    by_cases l : j < n-k
    · exact low j l S hs fun x hx y hy e => by rw [← h x hx, ← h y hy, earlier hi e]
    by_cases u : i < n-t
    · exact cross j hj (by omega) S hs fun x hx y hy e => by
        rw [← h x hx, ← h y hy, earlier u e]
    · exact top i (by omega) (by omega) S hs fun x hx y hy e => by
        rw [h x hx, h y hy, later hi e]

theorem conditioned_tests {p R n k t : ℕ} (C s : ℕ) (hp : 0 < p) (hr : 0 < R)
    (hc : R.Coprime p) (hw : Windows p R n k t) :
    Tests p (p*R) n 4 ((words p R n 1 C).filter (fits p R n C s)) := by
  rw [prescribed _ _ _ _ _ hr]
  exact narrow_tests _ hp hr hc hw

theorem nonempty_narrow {p R n k t : ℕ} (a : ℕ) (hr : 0 < R)
    (hw : Windows p R n k t) : (words p R n R a).Nonempty := by
  have hm : 0 < R^n*R := by positivity
  have h := (rounding ((p*R)^n) (R^n*R) a hm).2
  apply card_pos.mp
  unfold words
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,zero_add,one_mul] at h
  have := hw.enough
  omega

end Lumen.Narrow
