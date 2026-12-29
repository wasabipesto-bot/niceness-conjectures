import Proposal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Hits
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]
open Lumen.Narrow (words)

variable (x : Lower p R r) (w : Words p R m)
  (hk : k+l ≤ m) (hd : legal (path x w) (2*r+2*k))
  (hs : under (path x w) (2*r+2*k)) (hp : 3*(p/2+2*l) ≤ 2*p)
include hk hd hs hp

theorem total (hc : p.Coprime R) : run x (fun _ => 1) l k w = 1 := by
  have := NeZero.pos p
  exact retained hc x w hk hd hs (by omega)

theorem dominate (f : Words p R m → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (run x (fun v => ↑(f v)) l k w).re ≤ 3^(2*l) * roll f l k w := by
  rw [endpoint x w hk, unroll w hk,unroll w hk]
  simp only [Complex.re_expect,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [mul_expect]
  apply expect_le_expect
  intro a _
  rw [mul_expect]
  apply expect_le_expect
  intro b _
  have ha := freeze x w (by omega : k ≤ m) a.val b.val
  refine mul_le_mul_of_nonneg_right ?_ (hf _)
  apply coarse ((legal_eq ha).mpr hd) _ hp le_rfl
  intro c
  rw [used_eq ha]
  exact hs c

theorem compare_blocks (hc : p.Coprime R) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (run x (fun v => ↑(f (block v.1 k l) (block v.2 k l))) l k w).re ≤
      3^(2*l) * (𝔼 a ∈ words p R l 1 (start w.1 k),
        𝔼 b ∈ words p R l 1 (start w.2 k), f a b) := by
  rw [← uniform_blocks hc w hk f]
  exact dominate x w hk hd hs hp _ (fun _ => hf _ _)

theorem product_bound (hc : p.Coprime R) (f g : ℕ → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) {A B : ℝ}
    (ha : (𝔼 a ∈ words p R l 1 (start w.1 k), f a) ≤ A)
    (hb : (𝔼 b ∈ words p R l 1 (start w.2 k), g b) ≤ B) :
    (run x (fun v => ↑(f (block v.1 k l) * g (block v.2 k l))) l k w).re ≤
      3^(2*l) * (A*B) := by
  refine (compare_blocks x w hk hd hs hp hc (fun a b => f a * g b)
    (fun a b => mul_nonneg (hf a) (hg b))).trans ?_
  simp_rw [← mul_expect, ← expect_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (expect_nonneg fun b _ => hg b)
    ((expect_nonneg fun a _ => hf a).trans ha)) (by positivity)

end Lumen.Hits
end
