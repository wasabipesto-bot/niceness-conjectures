import Killed

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m k c a₀ l : ℕ} [NeZero p] [NeZero R]

omit [NeZero p] [NeZero R] in
theorem class_mod {x y : ℕ} (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hk : k ≤ m) (hy : y ≡ x [MOD p^(r+k)]) (e : ℕ) :
    rep p R (r+m) c e y ≡ rep p R (r+m) c e x
      [MOD (p*R)^r * ((p*R)^k * R^(m-k))] := by
  have he : (p*R)^r * ((p*R)^k * R^(m-k)) = p^(r+k) * R^(r+m) := by
    rw [mul_pow, mul_pow, mul_assoc (p^k), ← pow_add R k, Nat.add_sub_of_le hk, pow_add, pow_add]
    ring
  rw [he]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  have hn := pow_dvd_pow p (by omega : r+k ≤ r+m)
  have hd (t : ℕ) : R^(r+m) ∣ rep p R (r+m) c e t := dvd_mul_right _ _
  exact ⟨((spec hi e _).of_dvd hn).trans
    ((hy.pow e).trans ((spec hi e _).of_dvd hn).symm),
    (Nat.modEq_zero_iff_dvd.mpr (hd _)).trans (Nat.modEq_zero_iff_dvd.mpr (hd _)).symm⟩

omit [NeZero p] [NeZero R] in
theorem coset {u v : ℕ} (hk : k ≤ m) (hu : u ≡ v [MOD (p*R)^k * R^(m-k)]) :
    ∃ a : RingP p m, (u : DigitWord p R m) = v + embed p R m ((p : RingP p m)^k*a) := by
  let D := (p*R)^k * R^(m-k)
  have ha (t : ℕ) : (t : DigitWord p R m) =
      ↑(t%D) + embed p R m ((p : RingP p m)^k * ↑(t/D)) := by
    rw [shift_nat hk]
    unfold offsetStep
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (Nat.mod_add_div t D).symm
  refine ⟨↑(u/D) - ↑(v/D), ?_⟩
  have he : u%D = v%D := hu
  rw [mul_sub, map_sub, ha u, ha v, he]
  abel

theorem forget {x y : ℕ} (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hk : k ≤ m) (hy : y ≡ x [MOD p^(r+k)])
    (F : Lower p R r → Words p R m → ℂ) :
    redraw p R m k (F (low p R r m c y)) (words p R r m c y) =
    redraw p R m k (F (low p R r m c x)) (words p R r m c x) := by
  have hv (e : ℕ) := class_mod hc hi hk hy e
  have he (e : ℕ) : rep p R (r+m) c e y / (p*R)^r ≡
      rep p R (r+m) c e x / (p*R)^r [MOD (p*R)^k * R^(m-k)] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (fun t => t / (p*R)^r) (hv e)
  obtain ⟨a, ha⟩ := coset hk (he 2)
  obtain ⟨b, hb⟩ := coset hk (he 3)
  have hw : words p R r m c y = words p R r m c x + refresh p R m k (a,b) :=
    Prod.ext ha hb
  have hl : low p R r m c y = low p R r m c x := by
    rw [← consistent hc hi y, ← consistent hc hi x]
    have hz : y % p^r = x % p^r := hy.of_dvd (pow_dvd_pow _ (by omega))
    rw [hz]
  rw [hl, hw, ← refresh_exact hk, ← refresh_exact hk, translate]

theorem drop_lifts (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hk : k ≤ m) (hr : 1 ≤ r+k) (a₀ : ℕ) (F : Lower p R r → Words p R m → ℂ) :
    (𝔼 t : Fin (p^(r+m-1)),
      let y := a₀ + p*t.val
      redraw p R m k (F (low p R r m c y)) (words p R r m c y)) =
    (𝔼 t : Fin (p^(r+k-1)),
      let x := a₀ + p*t.val
      redraw p R m k (F (low p R r m c x)) (words p R r m c x)) := by
  let G (t : ℕ) := redraw p R m k (F (low p R r m c (a₀+p*t))) (words p R r m c (a₀+p*t))
  have hf : p^(r+k-1)*p^(m-k) = p^(r+m-1) := by rw [← pow_add]; congr 1; omega
  change (𝔼 t : Fin (p^(r+m-1)), G t.val) = 𝔼 t : Fin (p^(r+k-1)), G t.val
  rw [← radix hf (Nat.pow_pos (NeZero.pos p)) G]
  apply expect_congr rfl
  intro i _
  rw [← Fintype.expect_const (ι := Fin (p^(m-k))) (G i.val)]
  apply expect_congr rfl
  intro j _
  apply forget hc hi hk _ F
  rw [mul_add, ← add_assoc, ← mul_assoc p, ← pow_succ', Nat.sub_add_cancel hr,
    add_comm _ (p^(r+k) * j.val)]
  exact Nat.ModEq.modulus_mul_add

end Lumen.Law
end
