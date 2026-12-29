import SlotInputs

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Absolute (ChargeBound)
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

open Lumen.Energy (Words)
open Lumen.Continue (run mask under)
open Lumen.Tuple (av)
open Lumen.Absolute (coarse)

omit [NeZero p] in
theorem radix (hw : Narrow.Windows p R n l t) : R ≤ p^n := by
  have hr := NeZero.pos R
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R^n by positivity)
  calc
    _ ≤ 2*(R^n*R) := by omega
    _ ≤ (p*R)^n := hw.enough
    _ = _ := by rw [mul_pow,mul_comm]

theorem depth : 3/4 ≤ density (p*R) j ↔ 8*j ≤ p*R := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have h : (0:ℝ) < ↑(p*R) := by positivity
  unfold Family.density
  rw [le_sub_comm, div_le_iff₀ h]
  rw [show 1 - (3:ℝ)/4 = 1/4 by norm_num]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  rw [show (2:ℝ)*j*4 = 8*j by ring]
  exact_mod_cast Iff.rfl

variable {r m k : ℕ} {M : ℝ}

/-- All three bounds, with the maximum over the actual family as D.
    The sign is used in the maximum. The increments themselves are unsigned by slot. -/
theorem indexed_four (extra : Extras p R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hc : p.Coprime R)
    (hd : legal (path x w) (2*r+2*k)) (hs : under (path x w) (2*r+2*k))
    (hw : Narrow.Windows p R n l t) (hn : 1 ≤ n)
    (hb : 20*(2*(n+1)) ≤ 3*p) (hu : 8*(r+k) ≤ p*R) (hi : r+k+n < s)
    (hm : 4 ≤ M) (hx : ∀ a, Ready (extra a) n (r+k+n) M) (a : Slot p R n s) :
    let z := family n s extra a.2
    let D := discrepancy (family n s extra) (r+k) (path x w)
    let Z := fun v => change z (r+k+n) (path x v)
    (∀ v, |Z v| ≤ 2*z.arity*(M+1)/p) ∧
    av x w k n (fun v => |Z v|) ≤ coarse n z.arity / ((p:ℝ)*R) ∧
    |(run x (mask x (k+n) (fun v => ↑(Z v))) (n+1) k w).re| ≤
      Absolute.constant n z.arity * (D+1/p) / ((p:ℝ)*R) := by
  intro z D
  have h := inputs extra hc hw hn hi hm hx a.2
  have hp : 3*(p/2+2*(n+1)) ≤ 2*p := by omega
  have hr : p ≤ p*R := Nat.le_mul_of_pos_right p (NeZero.pos R)
  have hstep : 2*(r+k+n+1) ≤ p*R := by omega
  apply Absolute.four x w hk hc hd hs hp (radix hw) hstep z h.charge D
  intro hD u
  have hj : r+k ≤ s := by omega
  have he : discrepancy (family n s extra) (r+k) (path x w) ≤ D := le_rfl
  rw [← Nat.mul_add] at hd ⊢
  exact ⟨⟨l,t,hw⟩,balance extra hj hd (depth.mpr hu) hb hD.le he,
    word_tests extra hj he,h.size,h.separate,h.deadlines,(bound_iff _).mp he a.2⟩

end Lumen.Indexed
end
