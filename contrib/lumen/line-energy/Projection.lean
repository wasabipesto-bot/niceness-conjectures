import Compare
import Directions
import Lines

/- Contributor: Lumen, model GPT-6
   C4.36 §3.2 with the unweighted box error explicit. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators
variable {p R r m k c : ℕ}

def rep (p R i c e y : ℕ) := R^i * (c*y^e % p^i)

def words (p R r m c y : ℕ) : Words p R m :=
  (↑(rep p R (r+m) c 2 y / (p*R)^r), ↑(rep p R (r+m) c 3 y / (p*R)^r))

theorem spec {i : ℕ} (hi : R^i*c ≡ 1 [MOD p^i]) (e y : ℕ) :
    rep p R i c e y ≡ y^e [MOD p^i] := by
  have hr : c*y^e % p^i ≡ c*y^e [MOD p^i] := Nat.mod_mod _ _
  apply (hr.mul_left (R^i)).trans
  rw [← mul_assoc]
  simpa only [one_mul] using hi.mul_right (y^e)

theorem actual [NeZero p] (hp : 0 < p) (hr : 0 < R) (hc : p.Coprime R)
    (hm : m ≤ r) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (a t : ℕ) (z : RingP p m) :
    words p R r m c (a + p^m*t + p^r*z.val) =
      words p R r m c (a + p^m*t) + line p R m c a z := by
  let x := a + p^m*t
  let y := x + p^r*z.val
  have hd (e n : ℕ) : R^(r+m) ∣ rep p R (r+m) c e n := dvd_mul_right _ _
  obtain ⟨h₂,h₃⟩ := Lumen.Offset.lines hp hr hc hm hi
    (hd 2 x) (hd 3 x) (hd 2 y) (hd 3 y)
    (spec hi 2 x) (spec hi 3 x) (spec hi 2 y) (spec hi 3 y)
  have ha : (x : RingP p m) = a := by
    unfold x
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have lift (q : ℕ) :
      (↑(R^m*q) : ZMod ((p*R)^m)) = embed p R m (q : RingP p m) := by
    rw [embed_nat, Nat.cast_mul, Nat.cast_pow]
  have h₂' := (ZMod.natCast_eq_natCast_iff ..).mpr h₂
  have h₃' := (ZMod.natCast_eq_natCast_iff ..).mpr h₃
  rw [Nat.cast_add, lift] at h₂' h₃'
  push_cast at h₂' h₃'
  rw [ha, ZMod.natCast_zmod_val] at h₂' h₃'
  exact Prod.ext h₂' h₃'

/-- v has l-1 digits, i has k=m-l digits, t has r-m, z has m. -/
def sample (p R r m k c a₀ : ℕ) [NeZero p] (v i t : ℕ) (z : RingP p m) :=
  words p R r m c (root p k a₀ v i + p^m*t + p^r*z.val)

variable [NeZero p] [NeZero R]

def boxes (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] (v i : ℕ) :=
  error (fun (t : Fin (p^(r-m))) (z : RingP p m) => sample p R r m k c a₀ v i t z)

theorem projected {a₀ : ℕ} (ha : a₀.Coprime p) (hp : p.Prime) (hp' : 3 < p) (hc : p.Coprime R)
    (hm : m ≤ r) (hk : k < m) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖𝔼 v : Fin (p^(m-k-1)), 𝔼 i : Fin (p^k), 𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p m,
      G (root p k a₀ v i + p^m*t.val) *
        residual (refresh p R m k) f (sample p R r m k c a₀ v i t z)‖ ^ 2 ≤
    1 / (p : ℝ)^k + 4 * (𝔼 v : Fin (p^(m-k-1)), 𝔼 i : Fin (p^k), boxes p R r m k c a₀ v i) := by
  have hcp : c.Coprime p := by
    have hc' := Nat.coprime_of_mul_modEq_one (R^(r+m)) (by rw [mul_comm]; exact hi :
      c * R^(r+m) ≡ 1 [MOD p^(r+m)])
    exact hc'.of_dvd_right (dvd_pow_self _ (by omega))
  refine (jensen _).trans ?_
  rw [mul_expect, ← Fintype.expect_const (ι := Fin (p^(m-k-1))) (1 / (p : ℝ)^k),
      ← expect_add_distrib]
  apply expect_le_expect
  intro v _
  let d := fun i : Fin (p^k) => line p R m c (root p k a₀ v i)
  let w := fun (i : Fin (p^k)) (t : Fin (p^(r-m))) =>
    words p R r m c (root p k a₀ v i + p^m*t.val)
  let B := fun (i : Fin (p^k)) (t : Fin (p^(r-m))) => sample p R r m k c a₀ v i t
  let g := fun (i : Fin (p^k)) (t : Fin (p^(r-m))) => G (root p k a₀ v i + p^m*t.val)
  have ht := compare d (refresh p R m k) (directions hp hp' hcp ha v) w B
    (fun i t z => actual hp.pos (NeZero.pos R) hc hm hi _ _ z) f hf g (fun _ _ => hG _)
  rw [Fintype.card_fin, Nat.cast_pow] at ht
  exact ht

end Lumen.Energy
