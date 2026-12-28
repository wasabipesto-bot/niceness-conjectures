import Joint
import Cost

/- Contributor: Lumen, model GPT-6
   Unconditional box error and projection on the actual paired words. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

variable {p R k r m c a₀ : ℕ} [NeZero p] [NeZero R]

/-- This is the complex quantity on the left of C4.36 §3.2 (1) before taking norms.
    The parameter k is m minus the length being refreshed. -/
def correl (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R]
    (G : ℕ → ℂ) (f : Words p R m → ℂ) :=
  𝔼 v : Fin (p^(m-k-1)), 𝔼 i : Fin (p^k), 𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p m,
    G (root p k a₀ v i + p^m*t.val) *
      residual (refresh p R m k) f (sample p R r m k c a₀ v i t z)

theorem word_error {a : ℕ} (hp : p.Prime) (hp' : 3 < p)
    (hm : 0 < m) (hr : m ≤ r) (hc : c.Coprime p) (ha : a.Coprime p)
    (hB : (p*R)^m * p^k ≤ p^(((r+m)/2-m)/5)) :
    error (fun (t : Fin (p^(r-m))) (z : RingP p m) =>
      words p R r m c (a+p^m*t.val+p^r*z.val)) ≤ 22 / (p : ℝ)^k := by
  let H := (r+m)/2
  let L := r+m-H
  let d := (H-m)/5
  let K := H-d
  have h := joint (p := p) (R := R) (L := L) (K := K) (H := H)
    hp hp' hm hr (by unfold K d H; omega) (by unfold K; omega)
    (by unfold L H; omega) (by unfold L H; omega) hc ha
  have hb : 0 < (p*R)^m := Nat.pow_pos (Nat.mul_pos hp.pos (NeZero.pos R))
  have hd : (p*R)^m ≤ p^d := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)).trans hB
  have hcost := affordable (H := H) (m := m) (K := K) (d := d) hp'
    (by unfold K d H; omega) (by unfold K d; omega) (by unfold K d H; omega) hb hd
  have hdiv : (↑((p*R)^m : ℕ) : ℝ) / (p : ℝ)^d ≤ 1 / (p : ℝ)^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hB
  apply h.trans
  rw [show (22:ℝ)/p^k = 22*(1/(p : ℝ)^k) by ring]
  linarith only [hcost, hdiv]

theorem projection_bound (hp : p.Prime) (hp' : 3 < p) (ha : a₀.Coprime p)
    (hc : p.Coprime R) (hr : m ≤ r) (hk : k < m)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hB : (p*R)^m * p^k ≤ p^(((r+m)/2-m)/5))
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖correl p R r m k c a₀ G f‖^2 ≤ 89 / (p : ℝ)^k := by
  have hcp : c.Coprime p := by
    have hc' := Nat.coprime_of_mul_modEq_one (R^(r+m)) (by rw [mul_comm]; exact hi :
      c * R^(r+m) ≡ 1 [MOD p^(r+m)])
    exact hc'.of_dvd_right (dvd_pow_self _ (by omega))
  refine (projected ha hp hp' hc hr hk hi G hG f hf).trans ?_
  have hx : (𝔼 v : Fin (p^(m-k-1)), 𝔼 i : Fin (p^k), boxes p R r m k c a₀ v i) ≤
      22 / (p : ℝ)^k := by
    exact expect_le univ_nonempty fun v _ => expect_le univ_nonempty fun i _ =>
      word_error hp hp' (by omega) hr hcp (root_coprime hp ha k v i) hB
  calc
    _ ≤ 1 / (p : ℝ)^k + 4 * (22 / (p : ℝ)^k) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num))
    _ = _ := by ring

end Lumen.Energy
