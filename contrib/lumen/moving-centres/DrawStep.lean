import LastHits
import Across

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

open Lumen.Law Lumen.Adjacent
open Lumen.Energy (Words words)

variable {p R i j k n m r r' m' k' c c' : ℕ} [NeZero p] [NeZero R]

def exponential (z : Test p R) (i : ℕ) (t : ℝ) (d : Path p R) : ℂ :=
  ↑(Real.exp (t*dev z i d))

theorem as_paid (z : Test p R) (a₀ c : ℕ) (t : ℝ)
    (hi : r+m = i) (hk : m-k = n) (hj : r+k = j) :
    drawn p R r m k c a₀ (payoff z i t) =
      𝔼 a : Fin (p^(j-1)), paid p R r m k c (a₀+p*a.val) n (exponential z i t) := by
  subst i n j
  have e (x : Lower p R r) : (payoff z (r+m) t : Pay p R r m) x =
      fun v => exponential z (r+m) t (path x v) := funext (payoff_eq z t x)
  simp only [drawn,paid,rootPath,e]

/-- Signed increment on the long draw at one lower root. The time of the
    survival test is k+n. The continued draw itself takes n+1 pairs. -/
def contribution (z : Test p R) (r m k n c y : ℕ) (t : ℝ) : ℝ :=
  let x := Lumen.Bins.low p R r m c y
  let w := words p R r m c y
  let M := mass (path x w) (2*r+2*k)
  ((M : ℂ) * Continue.run x (Continue.mask x (k+n) (fun v =>
    let d := path x v
    ↑(Real.exp (t*dev z (r+k+n) d) * (Real.exp (t*change z (r+k+n) d) - 1))))
    (n+1) k w).re

theorem one_root (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m') (hp : p/2+2*(n+1)+1 ≤ p)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ) (z : Test p R) (t : ℝ) :
    (paid p R r m k c y (n+1) (exponential z (r+k+n+1) t) -
      paid p R r' m' k' c' y n (exponential z (r+k+n) t)).re ≤
      contribution z r m k n c y t := by
  have h := Continue.exponential hc he hk hk' hp hi hi' y
    (dev z (r+k+n)) (change z (r+k+n)) t (fun _ _ e => dev_eq z e)
  simp only [actual_change] at h
  exact h

/-- Both sides use the actual exponential test functions with their own
    centres and their own clipping times. The split may change. -/
theorem draw_step (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m') (hp : p/2+2*(n+1)+1 ≤ p)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (a₀ : ℕ) (z : Test p R) (t : ℝ) :
    (drawn p R r m k c a₀ (payoff z (r+k+n+1) t) -
      drawn p R r' m' k' c' a₀ (payoff z (r+k+n) t)).re ≤
      𝔼 a : Fin (p^(r+k-1)), contribution z r m k n c (a₀+p*a.val) t := by
  rw [as_paid z a₀ c t (by omega : r+m = r+k+n+1) (by omega : m-k = n+1) rfl,
    as_paid z a₀ c' t (by omega : r'+m' = r+k+n) (by omega : m'-k' = n) he.symm,
    ← expect_sub_distrib, Complex.re_expect]
  exact expect_le_expect fun a _ => one_root hc he hk hk' hp hi hi' (a₀+p*a.val) z t

end Lumen.Moving
end
