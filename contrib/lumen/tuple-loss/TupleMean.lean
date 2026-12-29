import LastHits
import Avoidance

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

/-- Real payoff averaged over the next n+1 pairs, with k pairs of the words fixed. -/
def av (x : Lower p R r) (w : Words p R m) (k n : ℕ) (f : Words p R m → ℝ) :=
  (run x (fun v => ↑(f v)) (n+1) k w).re

variable (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)
include hk

theorem expand (f : Words p R m → ℝ) :
    av x w k n f = 𝔼 a : Fin (p^(n+1)), 𝔼 b : Fin (p^(n+1)),
      let v := turn w k a.val b.val
      Hits.likelihood (path x v) (2*r+2*k) (2*(n+1)) * f v := by
  rw [av, Hits.endpoint x w hk, Hits.unroll w hk]
  simp only [Complex.re_expect,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem mono {f g : Words p R m → ℝ}
    (h : ∀ v, agree (path x v) (path x w) (2*(r+k)) → f v ≤ g v) :
    av x w k n f ≤ av x w k n g := by
  rw [expand x w hk,expand x w hk]
  apply expect_le_expect
  intro a _
  apply expect_le_expect
  intro b _
  apply mul_le_mul_of_nonneg_left _ (Hits.positive_or_zero ..)
  apply h
  rw [Nat.mul_add]
  exact freeze x w (by omega) _ _

theorem add (f g : Words p R m → ℝ) :
    av x w k n (fun v => f v + g v) = av x w k n f + av x w k n g := by
  simp only [expand x w hk,mul_add,expect_add_distrib]

theorem sub (f g : Words p R m → ℝ) :
    av x w k n (fun v => f v - g v) = av x w k n f - av x w k n g := by
  simp only [expand x w hk,mul_sub,expect_sub_distrib]

theorem scale (c : ℝ) (f : Words p R m → ℝ) :
    av x w k n (fun v => c * f v) = c * av x w k n f := by
  rw [expand x w hk,expand x w hk,mul_expect]
  apply expect_congr rfl
  intro a _
  rw [mul_expect]
  apply expect_congr rfl
  intro b _
  exact mul_left_comm ..

theorem sum_av {α : Type} (s : Finset α) (f : α → Words p R m → ℝ) :
    av x w k n (fun v => ∑ a ∈ s, f a v) = ∑ a ∈ s, av x w k n (f a) := by
  simp only [expand x w hk,mul_sum,expect_sum_comm]

theorem const_av (hc : p.Coprime R)
    (h : Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D) (c : ℝ) :
    av x w k n (fun _ => c) = c := by
  have hc' := scale x w hk c (fun _ => 1)
  simpa only [mul_one,av,Complex.ofReal_one,normalized hc x w hk (Fine.ample h),
    Complex.one_re] using hc'

end Lumen.Tuple
end
