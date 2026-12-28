import Boxes
import Projection

/- Contributor: Lumen, model GPT-6
   Two splits of the same p-adic root class. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators NNRat

variable {V : Type} [AddCommMonoid V] [Module ℚ≥0 V]

theorem radix {A B C : ℕ} (h : A * B = C) (ha : 0 < A) (F : ℕ → V) :
    (𝔼 i : Fin A, 𝔼 j : Fin B, F (i.val+A*j.val)) = 𝔼 t : Fin C, F t.val := by
  have ht (i : Fin A) (j : Fin B) : i.val+A*j.val < C := by
    have h₁ := Nat.mul_le_mul_left A j.isLt
    rw [show j.val.succ = j.val+1 by rfl, mul_add, mul_one, h] at h₁
    omega
  let e := fun x : Fin A × Fin B => (⟨_,ht x.1 x.2⟩ : Fin C)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by simp [h]⟩
    intro t
    have hv : t.val / A < B :=
      (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm, h]; exact t.isLt)
    exact ⟨(⟨_,Nat.mod_lt t.val ha⟩,⟨_,hv⟩), Fin.ext (Nat.mod_add_div t.val A)⟩
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_bijective e he _ _ (fun _ => rfl)

theorem units {N : ℕ} [NeZero N] (F : ℕ → V) :
    (𝔼 z : ZMod N, F z.val) = 𝔼 j : Fin N, F j.val := by
  let e := fun z : ZMod N => (⟨z.val,z.val_lt⟩ : Fin N)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => ZMod.val_injective N (congrArg Fin.val h), by simp [ZMod.card]⟩
  exact Fintype.expect_bijective e he _ _ (fun _ => rfl)

variable {p R m r H K k a c : ℕ} [NeZero p]

theorem split_at (a : ℕ) (hm : m ≤ r) (hc : (r-m)+H = k) (F : ℕ → ℝ) :
    (𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p H, F (a + p^m*t.val + p^r*z.val)) =
    𝔼 t : Fin (p^k), F (a + p^m*t.val) := by
  rw [← radix (A := p^(r-m)) (B := p^H) (by rw [← pow_add, hc])
      (Nat.pow_pos (NeZero.pos p)) (fun t => F (a+p^m*t))]
  apply expect_congr rfl
  intro i _
  rw [units (fun z => F (a+p^m*i.val+p^r*z))]
  apply expect_congr rfl
  intro j _
  rw [mul_add (p^m), ← mul_assoc (p^m), ← pow_add, Nat.add_sub_of_le hm, add_assoc]

theorem both_splits {l : ℕ} (hm : m ≤ r) (hk : m ≤ K) (hK : K ≤ l)
    (hlen : l+H = r+m) (a : ℕ) (F : ℕ → ℝ) :
    (𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p m, F (a+p^m*t.val+p^r*z.val)) =
    𝔼 v : Fin (p^(l-K)), 𝔼 i : Fin (p^(K-m)), 𝔼 z : RingP p H,
       F (atRoot p m (K-m) a v i+p^l*z.val) := by
  rw [split_at a hm (show r-m+m = r by omega) F,
      ← split_at a (show m ≤ l by omega) (show l-m+H = r by omega) F]
  rw [← radix (A := p^(K-m)) (B := p^(l-K)) (C := p^(l-m))
    (by rw [← pow_add]; congr 1; omega) (Nat.pow_pos (NeZero.pos p))
    (fun t => 𝔼 z : RingP p H, F (a+p^m*t+p^l*z.val)), expect_comm]
  rfl

variable [NeZero R]

theorem exact_label (r m c y e : ℕ) :
    (↑(rep p R (r+m) c e y / (p*R)^r) : ZMod ((p*R)^m)).val =
    cell (p^(r+m)) ((p*R)^m) (c*y^e) := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  let T := c*y^e % p^(r+m)
  have he : rep p R (r+m) c e y / (p*R)^r = cell (p^(r+m)) ((p*R)^m) (c*y^e) := by
    change R^(r+m)*T/(p*R)^r = (p*R)^m*T/p^(r+m)
    rw [pow_add, mul_pow, mul_pow, pow_add, mul_comm (p^r) (R^r),
        mul_comm (p^r) (p^m), mul_assoc, mul_assoc,
        Nat.mul_div_mul_left _ _ (Nat.pow_pos hr), Nat.mul_div_mul_left _ _ (Nat.pow_pos hp)]
  rw [ZMod.val_natCast, he, Nat.mod_eq_of_lt]
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp)).mpr
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.pow_pos hp)) (by positivity)

def coords (w : Words p R m) := (w.1.val, w.2.val)

theorem identify (r m c y : ℕ) :
    coords (words p R r m c y) = target (p^(r+m)) ((p*R)^m) c y :=
  Prod.ext (exact_label r m c y 2) (exact_label r m c y 3)

end Lumen.Energy
