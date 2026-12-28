import Reindex

/- Contributor: Lumen, model GPT-6
   Joint word error from a uniform one-sided bound per box. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

theorem l1 {X U W : Type} [Fintype X] [Fintype U] [Fintype W]
    [Nonempty X] [Nonempty U] [Nonempty W] [DecidableEq W]
    (B : X → U → W) {C : ℝ} (h : ∀ w, mass B w ≤ C) :
    error B ≤ 2 * (Fintype.card W * C - 1) := by
  have total : ∑ w, mass B w = 1 := by
    simp only [mass, ← expect_sum_comm]
    simp
  have hm : (1:ℝ) ≤ Fintype.card W * C := by
    rw [← total]
    simpa using (sum_le_sum (s := univ) (fun w _ => h w))
  have hw : 0 < (Fintype.card W : ℝ) := by positivity
  have hu : 1 / (Fintype.card W : ℝ) ≤ C :=
    (div_le_iff₀ hw).mpr (by rwa [mul_comm])
  have he : ∑ _w : W, 1 / (Fintype.card W : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hw.ne']
  calc
    _ ≤ ∑ w, (C - mass B w + (C - 1 / (Fintype.card W : ℝ))) := by
      apply sum_le_sum
      intro w _
      exact abs_le.mpr ⟨by linarith [h w], by linarith [h w]⟩
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, he, total, sum_const,
        card_univ, nsmul_eq_mul]
      ring

variable {p R m r H K L k a c : ℕ} [NeZero p] [NeZero R]

theorem joint (hp : p.Prime) (hp' : 3 < p) (hm : 0 < m) (hr : m ≤ r)
    (hk : m ≤ K) (hK : K ≤ H) (hl : H ≤ L) (hlen : L+H = r+m)
    (hc : c.Coprime p) (ha : a.Coprime p) :
    error (fun (t : Fin (p^(r-m))) (z : RingP p m) =>
      words p R r m c (a + p^m*t.val + p^r*z.val)) ≤
      2 * ((↑((p*R)^m : ℕ) : ℝ)^2 * upper p H K m ((p*R)^m) - 1) := by
  have hcard : (↑(Fintype.card (Words p R m)) : ℝ) = (↑((p*R)^m : ℕ) : ℝ)^2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  rw [← hcard]
  apply l1
  intro w
  let F := fun y => if words p R r m c y = w then (1 : ℝ) else 0
  refine le_trans (le_of_eq (both_splits (p := p) hr hk (hK.trans hl) hlen a F)) ?_
  apply expect_le univ_nonempty
  intro v _
  have hf (y : ℕ) : F y =
      if target (p^(L+H)) ((p*R)^m) c y = coords w then (1 : ℝ) else 0 := by
    have hinj : Function.Injective (coords (p := p) (R := R) (m := m)) := by
      intro x y hxy
      exact Prod.ext (ZMod.val_injective _ (congrArg Prod.fst hxy))
        (ZMod.val_injective _ (congrArg Prod.snd hxy))
    simp only [hlen, ← identify, hinj.eq_iff, F]
  simp_rw [hf]
  exact box hp hp' hm hk hK hl (Nat.pow_pos (Nat.mul_pos hp.pos (NeZero.pos R))) hc ha v (coords w)

end Lumen.Energy
