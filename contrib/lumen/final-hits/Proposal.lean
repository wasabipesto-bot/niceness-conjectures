import Likelihood
import Completion

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Hits
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]
open Lumen.Narrow (words)

variable {V : Type} [AddCommMonoid V] [Module ℚ≥0 V]

omit [NeZero R] in
theorem unroll (w : Words p R m) (hk : k+l ≤ m) (f : Words p R m → V) :
    roll f l k w =
      𝔼 a : Fin (p^l), 𝔼 b : Fin (p^l), f (turn w k a.val b.val) := by
  induction l generalizing w k with
  | zero =>
    rw [pow_zero]
    simp [roll, turn, shift, Lumen.Energy.offsetStep]
  | succ l ih =>
    have he : p * p^l = p^(l+1) := (pow_succ' _ _).symm
    rw [roll, ← Lumen.Energy.radix he (NeZero.pos p)
      (fun i => 𝔼 b : Fin (p^(l+1)), f (turn w k i b.val))]
    apply expect_congr rfl
    intro a _
    simp_rw [ih _ (by omega : k+1+l ≤ m)]
    rw [expect_comm]
    apply expect_congr rfl
    intro u _
    rw [← Lumen.Energy.radix he (NeZero.pos p) (fun j => f (turn w k (a.val+p*u.val) j))]
    apply expect_congr rfl
    intro b _
    apply expect_congr rfl
    intro v _
    rw [turn_step _ (by omega : k < m)]

def start (w : DigitWord p R m) (k : ℕ) := w.val / (p*R)^k

def block (w : DigitWord p R m) (k l : ℕ) := start w k % (p*R)^l

def readBlock (w : DigitWord p R m) (k l : ℕ) (a : Fin (p^l)) :=
  block (shift w k a.val) k l

theorem actual (w : DigitWord p R m) (hk : k+l ≤ m) (a : Fin (p^l)) :
    readBlock w k l a = (start w k + R^(m-k)*a.val) % (p*R)^l := by
  unfold readBlock block start
  rw [← Nat.mod_mul_right_div_self, ← pow_add, value,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk), pow_add, Nat.mod_mul_right_div_self,
    mul_assoc ((p*R)^k), Nat.add_mul_div_left _ _ (Nat.pow_pos (NeZero.pos (p*R)))]

theorem inject (hc : p.Coprime R) (w : DigitWord p R m) (hk : k+l ≤ m) :
    Function.Injective (readBlock w k l) := by
  intro a b e
  rw [actual _ hk,actual _ hk] at e
  have hd : p^l ∣ (p*R)^l := pow_dvd_pow_of_dvd (dvd_mul_right p R) l
  have h : R^(m-k)*a.val ≡ R^(m-k)*b.val [MOD p^l] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (Nat.ModEq.of_dvd hd e)
  have hv : a.val%(p^l) = b.val%(p^l) :=
    Nat.ModEq.cancel_left_of_coprime ((hc.pow_left l).pow_right (m-k)) h
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv)

theorem image_words (hc : p.Coprime R) (w : DigitWord p R m) (hk : k+l ≤ m) :
    univ.image (readBlock w k l) = words p R l 1 (start w k) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    rw [actual w hk]
    have hd : R^l ∣ (p*R)^l := pow_dvd_pow_of_dvd (dvd_mul_left R p) l
    refine Lumen.Narrow.mem_band.mpr ⟨Nat.mod_lt _ (NeZero.pos _),?_⟩
    rw [mul_one]
    have he : R^l ∣ R^(m-k)*a.val := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_eq_zero_of_dvd he, add_zero, Nat.mod_mod]
  · rw [card_image_of_injective _ (inject hc w hk),card_univ,Fintype.card_fin,
      Lumen.Narrow.ordinary _ _ _ _ (NeZero.pos _)]

theorem uniform_blocks (hc : p.Coprime R) (w : Words p R m) (hk : k+l ≤ m)
    (f : ℕ → ℕ → V) :
    roll (fun v => f (block v.1 k l) (block v.2 k l)) l k w =
      𝔼 a ∈ words p R l 1 (start w.1 k), 𝔼 b ∈ words p R l 1 (start w.2 k), f a b := by
  rw [unroll w hk, ← image_words hc _ hk, ← image_words hc _ hk,
    expect_image (inject hc w.1 hk).injOn]
  apply expect_congr rfl
  intro a _
  rw [expect_image (inject hc w.2 hk).injOn]
  rfl

theorem last_digit (w : DigitWord p R m) (k n : ℕ) :
    Lumen.Narrow.digit (p*R) n (block w k (n+1)) = (digit w (k+n)).val := by
  unfold Lumen.Narrow.digit block start digit
  rw [pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mod,Nat.div_div_eq_div_mul,← pow_add]

end Lumen.Hits
end
