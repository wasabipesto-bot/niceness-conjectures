import FreePair

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

/-- The same proposal tree as Law.draw. Only zero and repeats are refused. -/
def run (x : Lower p R r) (f : Words p R m → ℂ) : ℕ → ℕ → Words p R m → ℂ
  | 0, _, w => f w
  | l+1, k, w => 𝔼 a : Fin p, 𝔼 b : Fin p,
      let v := turn w k a.val b.val
      (density x v k : ℂ) * run x f l (k+1) v

theorem normalized (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+l ≤ m) (hd : room (path x w) (2*r+2*k) (2*l)) :
    run x (fun _ => 1) l k w = 1 := by
  induction l generalizing k w with
  | zero => rfl
  | succ l ih =>
    have ht : k < m := by omega
    have h := congrArg Complex.ofReal (pair_average hc x w ht hd)
    simp only [Complex.ofReal_expect,Complex.ofReal_one] at h
    rw [run]
    refine Eq.trans ?_ h
    apply expect_congr rfl
    intro a _
    apply expect_congr rfl
    intro b _
    dsimp only
    by_cases he : density x (turn w k a.val b.val) k = 0
    · rw [he,Complex.ofReal_zero,zero_mul]
    · rw [ih _ (by omega) (pair_room x w ht a.val b.val hd he),mul_one]

theorem retained (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+l ≤ m) (hl : legal (path x w) (2*r+2*k)) (hs : under (path x w) (2*r+2*k))
    (hp : p/2 + 2*l + 1 ≤ p) : run x (fun _ => 1) l k w = 1 :=
  normalized hc x w hk (start_room hl hs hp)

theorem run_le (x : Lower p R r) (w : Words p R m) (l k : ℕ)
    {f g : Words p R m → ℂ} (hf : ∀ z, (f z).re ≤ (g z).re) :
    (run x f l k w).re ≤ (run x g l k w).re := by
  induction l generalizing k w with
  | zero => exact hf w
  | succ l ih =>
    rw [run,run,Complex.re_expect,Complex.re_expect]
    apply expect_le_expect
    intro a _
    rw [Complex.re_expect,Complex.re_expect]
    apply expect_le_expect
    intro b _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (ih _ _) (density_nonneg ..)

theorem separate (x : Lower p R r) (w : Words p R m) (k n l : ℕ)
    (f : Words p R m → ℂ) :
    run x f (n+l) k w = run x (run x f l (k+n)) n k w := by
  induction n generalizing w k with
  | zero => rw [zero_add,Nat.add_zero,run]
  | succ n ih =>
    rw [Nat.succ_add,show k+(n+1)=k+1+n by omega]
    simp only [run,ih]

theorem last_pair (x : Lower p R r) (w : Words p R m) (n : ℕ) (hk : k+n < m)
    (f : Words p R m → ℂ) :
    run x f (n+1) k w = run x (fun u =>
      𝔼 a : Fin p, 𝔼 b : Fin p,
        let v := turn u (k+n) a.val b.val
        ((rate (path x u) (2*r+2*(k+n)) (digit (shift u.1 (k+n) a.val) (k+n)) *
          rate (path x (turn u (k+n) a.val 0)) (2*r+2*(k+n)+1)
            (digit (shift u.2 (k+n) b.val) (k+n)) : ℝ) : ℂ) * f v) n k w := by
  rw [separate x w k n 1]
  apply congrArg (fun g => run x g n k w)
  funext u
  simp only [run, ordered x u hk]

end Lumen.Continue
end
