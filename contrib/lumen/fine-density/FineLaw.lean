import Ratios

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fine
open Lumen.Bins (offset available)
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n j t i : ℕ} [NeZero p] [NeZero R]
variable {d : Path p R} {u D : ℝ}

theorem average {V : Type} [Fintype V] {f g : V → ℝ} {A E : ℝ}
    (h : ∀ v, |A * f v - g v| ≤ E * g v) :
    |A * (𝔼 v, f v) - (𝔼 v, g v)| ≤ E * (𝔼 v, g v) := by
  rw [abs_le,← neg_mul,mul_expect,mul_expect,← expect_sub_distrib,mul_expect]
  constructor
  · exact expect_le_expect fun v _ => by rw [neg_mul]; exact (abs_le.mp (h v)).1
  · exact expect_le_expect fun v _ => (abs_le.mp (h v)).2

theorem weighted (h : Balanced d j t u D) (y : ℝ) (hy : 0 ≤ y) :
    let v := if legal d (j+t) then y else 0
    |u^t * (∏ a ∈ range t, rate d (j+a) (d (j+a))) * y - v| ≤
      err t (D+(t:ℝ)/p) * v := by
  dsimp only
  have hh := mul_le_mul_of_nonneg_right (relative h le_rfl) hy
  rw [← abs_of_nonneg hy] at hh
  simp only [← abs_mul,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul] at hh
  simpa only [mul_assoc,abs_of_nonneg hy] using hh

def partialWeight (d : Path p R) (j i : ℕ) :=
  ∏ a ∈ range i, rate d (j+a) (d (j+a))

theorem advance (x : Lower p R r) (w : Words p R m) (hk : k < m)
    (he : j+i = 2*r+2*k) (a b : ℕ) :
    let v := turn w k a b
    partialWeight (path x v) j (i+2) = partialWeight (path x w) j i * density x v k := by
  intro v
  have ha : agree (path x v) (path x w) (j+i) := by rw [he]; exact freeze x w hk.le a b
  have hw : partialWeight (path x v) j i = partialWeight (path x w) j i := by
    apply prod_congr rfl
    intro q hq
    rw [mem_range] at hq
    rw [rate_eq (show agree (path x v) (path x w) (j+q) from
      fun s hs => ha s (by omega)),ha _ (by omega)]
  rw [← hw]
  unfold partialWeight density
  rw [prod_range_succ,prod_range_succ,Nat.add_succ,he,mul_assoc]

/-- Reference expectation restricted to a legal endpoint. -/
def restrict (x : Lower p R r) (a : ℕ) (f : Words p R m → ℝ) (v : Words p R m) :=
  if legal (path x v) a then f v else 0

theorem progress (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) j t u D) (he : j+i = 2*r+2*k) (ht : i+2*l = t)
    (f : Words p R m → ℝ) (hf : ∀ v, 0 ≤ f v) :
    |u^t * partialWeight (path x w) j i * (run x (fun v => ↑(f v)) l k w).re -
      roll (restrict x (j+t) f) l k w| ≤
      err t (D+(t:ℝ)/p) * roll (restrict x (j+t) f) l k w := by
  induction l generalizing k w i with
  | zero =>
    have : i = t := by omega
    rw [this, run,roll,Complex.ofReal_re]
    exact weighted h (f w) (hf w)
  | succ l ih =>
    have hkm : k < m := by omega
    rw [run,roll,Complex.re_expect]
    apply average
    intro a
    rw [Complex.re_expect]
    apply average
    intro b
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have ha : agree (path x (turn w k a.val b.val)) (path x w) j :=
      fun q hq => freeze x w hkm.le a.val b.val q (by omega)
    have step := ih _ (by omega : k+1+l ≤ m) (move h ha)
      (by omega : j+(i+2) = 2*r+2*(k+1)) (by omega)
    rw [advance x w hkm he a.val b.val] at step
    simpa only [mul_assoc] using step

theorem transfer (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) (2*r+2*k) (2*l) u D)
    (f : Words p R m → ℝ) (hf : ∀ v, 0 ≤ f v) :
    let M := roll (restrict x (2*r+2*k+2*l) f) l k w
    |u^(2*l) * (run x (fun v => ↑(f v)) l k w).re - M| ≤
      err (2*l) (D+↑(2*l : ℕ)/p) * M := by
  simpa only [partialWeight,range_zero,prod_empty,mul_one] using
    progress x w hk h (i := 0) rfl (zero_add _) f hf

theorem certain (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) (2*r+2*k) (2*l) u D) :
    run x (fun _ => 1) l k w = 1 :=
  normalized hc x w hk (ample h)

theorem unmask_aux (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) j t u D) (hj : j ≤ 2*r+2*k)
    (ha : j ≤ 2*r+2*n) (hb : 2*r+2*n ≤ j+t) (f : Words p R m → ℂ) :
    run x (mask x n f) l k w = run x f l k w := by
  induction l generalizing k w with
  | zero =>
    have hs : survives x w n := by
      unfold survives
      have hh := no_cap h (show 2*r+2*n-j ≤ t by omega)
      rwa [Nat.add_sub_of_le ha] at hh
    rw [run,run,mask,ite_eq_left hs]
  | succ l ih =>
    rw [run,run]
    apply expect_congr rfl
    intro a _
    apply expect_congr rfl
    intro b _
    have he : agree (path x (turn w k a.val b.val)) (path x w) j :=
      fun q hq => freeze x w (by omega : k ≤ m) a.val b.val q (by omega)
    dsimp only
    rw [ih _ (by omega : k+1+l ≤ m) (move h he) (by omega)]

theorem unmask (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) (2*r+2*k) (2*l) u D) (hn : n ≤ l)
    (f : Words p R m → ℂ) :
    run x (mask x (k+n) f) l k w = run x f l k w :=
  unmask_aux x w hk h le_rfl (by omega) (by omega) f

theorem unrestricted (x : Lower p R r) (w : Words p R m) (hk : k+l ≤ m)
    (h : Balanced (path x w) (2*r+2*k) (2*l) u D) (f : Words p R m → ℂ) :
    draw x f l k w = run x f l k w := by
  have hs : survives x w k := by
    have he := no_cap h (Nat.zero_le _)
    exact he
  rw [at_stop x w hk hs,unmask x w hk h le_rfl]

end Lumen.Fine
end
