import Survive

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

theorem run_const (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m) (hk : k < m)
    (hd : room (path x w) (2*r+2*k) 2) (f : Words p R m → ℂ)
    (hf : ∀ a b, f (turn w k a b) = f w) :
    run x f 1 k w = f w := by
  have h := congrArg Complex.ofReal (pair_average (l := 0) hc x w hk hd)
  simp only [Complex.ofReal_expect,Complex.ofReal_one] at h
  simp only [run,hf,← expect_mul,h,one_mul]

/-- Among paths of positive density the final pair can always be drawn.
    A function of the earlier letters keeps exactly the same expectation. -/
theorem unchanged (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n < m) (hd : room (path x w) (2*r+2*k) (2*(n+1))) (f : Words p R m → ℂ)
    (hf : ∀ u a b, f (turn u (k+n) a b) = f u) :
    run x f (n+1) k w = run x f n k w := by
  induction n generalizing k w with
  | zero => exact run_const hc x w hk hd f (hf w)
  | succ n ih =>
    have ht : k < m := by omega
    conv_lhs => rw [run]
    conv_rhs => rw [run]
    apply expect_congr rfl
    intro a _
    apply expect_congr rfl
    intro b _
    dsimp only
    by_cases he : density x (turn w k a.val b.val) k = 0
    · rw [he,Complex.ofReal_zero,zero_mul,zero_mul]
    · rw [show k+(n+1) = k+1+n by omega] at hf
      rw [ih _ (by omega) (pair_room x w ht a.val b.val hd he) hf]

theorem run_sub (x : Lower p R r) (w : Words p R m) (n k j : ℕ)
    (f g : Words p R m → ℂ) :
    run x (mask x j (fun v => f v - g v)) n k w =
      run x (mask x j f) n k w - run x (mask x j g) n k w := by
  induction n generalizing k w with
  | zero => simp only [run,mask]; split <;> simp
  | succ n ih => simp only [run,ih,mul_sub,expect_sub_distrib]

theorem room_of_mass {d : Path p R} {h : ℕ} (hm : mass d n ≠ 0)
    (hp : p/2 + h + 1 ≤ p) : room d n h := by
  apply start_room _ _ hp
  · by_contra he
    simp [mass,he] at hm
  · exact of_not_not (fun e => hm (mass_zero e))

theorem old_value (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n < m) (hp : p/2 + 2*(n+1) + 1 ≤ p)
    (g : Words p R m → ℂ) (hg : ∀ u a b, g (turn u (k+n) a b) = g u) :
    let M := mass (path x w) (2*r+2*k)
    (M : ℂ)*draw x g n k w = (M : ℂ)*run x (mask x (k+n) g) (n+1) k w := by
  intro M
  by_cases h : M = 0
  · rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [unchanged hc x w hk (room_of_mass h hp) _ (by
      intro u a b
      simp only [mask,freeze_cap x u hk.le,hg])]
    exact weighted x w hk.le g

theorem increment (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+n < m) (hp : p/2 + 2*(n+1) + 1 ≤ p)
    (f g : Words p R m → ℂ) (hf : ∀ v, 0 ≤ (f v).re)
    (hg : ∀ u a b, g (turn u (k+n) a b) = g u) :
    let M := mass (path x w) (2*r+2*k)
    ((M : ℂ)*draw x f (n+1) k w - (M : ℂ)*draw x g n k w).re ≤
      ((M : ℂ)*run x (mask x (k+n) (fun v => f v - g v)) (n+1) k w).re := by
  intro M
  have he := old_value hc x w hk hp g hg
  dsimp only at he
  unfold M
  rw [he,run_sub,mul_sub,Complex.sub_re,Complex.sub_re]
  apply sub_le_sub _ (le_refl _)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases h : survives x w k
  · exact mul_le_mul_of_nonneg_left (drop_last x w hk h f hf) (nonneg ..)
  · rw [mass_zero h,zero_mul,zero_mul]

end Lumen.Continue
end
