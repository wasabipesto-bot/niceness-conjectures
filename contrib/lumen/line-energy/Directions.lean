import Energy

/- Contributor: Lumen, model GPT-6
   The square and cube line directions, grouped by high digits of the root. -/
noncomputable section
namespace Lumen.Energy
open Finset

abbrev RingP (p m : ℕ) := ZMod (p^m)
abbrev Words (p R m : ℕ) := ZMod ((p*R)^m) × ZMod ((p*R)^m)

def embed (p R m : ℕ) : RingP p m →+ ZMod ((p*R)^m) :=
  ZMod.lift (p^m) ⟨(AddMonoidHom.mulLeft ((R : ZMod ((p*R)^m))^m)).comp
    (Int.castAddHom _), by
      change (R : ZMod ((p*R)^m))^m * ((↑(p^m : ℕ) : ℤ) : ZMod ((p*R)^m)) = 0
      rw [Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← mul_pow, ZMod.natCast_self]⟩

theorem embed_nat (p R m t : ℕ) :
    embed p R m t = (R : ZMod ((p*R)^m))^m * t := by
  unfold embed
  rw [← Int.cast_natCast (R := RingP p m) t, ZMod.lift_coe]
  simp

def line (p R m c a : ℕ) : RingP p m →+ Words p R m :=
  AddMonoidHom.mk' (fun z =>
    (embed p R m (c*(2*a*z)), embed p R m (c*(3*a^2*z)))) (by
      intro x y
      simp [mul_add])

def refresh (p R m k : ℕ) : RingP p m × RingP p m →+ Words p R m :=
  AddMonoidHom.mk' (fun t =>
    (embed p R m ((p : RingP p m)^k*t.1), embed p R m ((p : RingP p m)^k*t.2))) (by
      intro x y
      simp [mul_add])

def root (p k a₀ v u : ℕ) := a₀ + p * (u + p^k*v)

variable {p R m k : ℕ}

theorem gap (hp : p.Prime) {d : ℕ} (hd : 0 < d) (hb : d < p^k) :
    ((p : RingP p m)*d) ∣ (p : RingP p m)^k := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^m))
  have hjk : j < k := by
    have ht := Nat.le_of_dvd hd (Nat.gcd_dvd_left d (p^m))
    rw [hj] at ht
    by_contra! h
    exact (not_le_of_gt hb) ((Nat.pow_le_pow_right hp.pos h).trans ht)
  have e := congrArg (fun t : ℤ => (t : RingP p m)) (Nat.gcd_eq_gcd_ab d (p^m))
  rw [hj, Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_pow] at e
  obtain ⟨z, hz⟩ := pow_dvd_pow (p : RingP p m) (show j+1 ≤ k by omega)
  refine ⟨(↑(Nat.gcdA d (p^m)) : RingP p m) * z, ?_⟩
  rw [hz, pow_succ, e]
  ring

theorem diff_dvd (hp : p.Prime) (a₀ v : ℕ) (i j : Fin (p^k)) (hn : i ≠ j) :
    ((root p k a₀ v j : RingP p m) - root p k a₀ v i) ∣ (p : RingP p m)^k := by
  have aux (x y : Fin (p^k)) (hlt : x < y) :
      ((root p k a₀ v y : RingP p m) - root p k a₀ v x) ∣ (p : RingP p m)^k := by
    have hl : x.val < y.val := hlt
    have he : (root p k a₀ v y : RingP p m) - root p k a₀ v x =
        (p : RingP p m) * ((y.val-x.val : ℕ) : RingP p m) := by
      unfold root
      rw [Nat.cast_sub hl.le]
      push_cast
      ring
    rw [he]
    exact gap hp (by omega) (by omega)
  rcases lt_or_gt_of_ne hn with h|h
  · exact aux i j h
  · rw [← neg_dvd, neg_sub]
    exact aux j i h

theorem root_coprime (hp : p.Prime) {a₀ : ℕ} (ha : a₀.Coprime p) (k v u : ℕ) :
    (root p k a₀ v u).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  exact hp.coprime_iff_not_dvd.mp ha.symm
    ((Nat.dvd_add_left (dvd_mul_right p (u + p^k*v))).mp he)

def raw (p m c a : ℕ) : RingP p m →+ RingP p m × RingP p m :=
  AddMonoidHom.mk' (fun z => (c*(2*a*z), c*(3*a^2*z))) (by
    intro x y
    simp [mul_add])

def grid (p m k : ℕ) : RingP p m × RingP p m →+ RingP p m × RingP p m :=
  AddMonoidHom.mk' (fun t => ((p : RingP p m)^k*t.1, (p : RingP p m)^k*t.2)) (by
    intro x y
    simp [mul_add])

theorem rawSpan {c a b : ℕ} (hc : IsUnit (c : RingP p m))
    (ha : IsUnit (a : RingP p m)) (hb : IsUnit (b : RingP p m))
    (h6 : IsUnit (6 : RingP p m))
    (hd : ((b : RingP p m) - a) ∣ (p : RingP p m)^k)
    (t : RingP p m × RingP p m) :
    ∃ x y, grid p m k t = raw p m c a x + raw p m c b y := by
  have he : (6 : RingP p m)*c^2*a*b*((b : RingP p m)-a) ∣ (p : RingP p m)^k := by
    have hu : IsUnit ((6 : RingP p m)*c^2*a*b) :=
      ((h6.mul (hc.pow 2)).mul ha).mul hb
    simpa only [one_mul] using mul_dvd_mul (hu.dvd (a := 1)) hd
  obtain ⟨z, hz⟩ := he
  refine ⟨z*(c*(3*(b : RingP p m)^2)*t.1 - c*(2*(b : RingP p m))*t.2),
    z*(c*(2*(a : RingP p m))*t.2 - c*(3*(a : RingP p m)^2)*t.1), ?_⟩
  apply Prod.ext <;>
    simp only [grid, raw, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add] <;>
    rw [hz] <;> ring

theorem span {c a b : ℕ} (hc : IsUnit (c : RingP p m))
    (ha : IsUnit (a : RingP p m)) (hb : IsUnit (b : RingP p m))
    (h6 : IsUnit (6 : RingP p m))
    (hd : ((b : RingP p m) - a) ∣ (p : RingP p m)^k)
    (t : RingP p m × RingP p m) :
    ∃ x y, refresh p R m k t = line p R m c a x + line p R m c b y := by
  obtain ⟨x, y, he⟩ := rawSpan hc ha hb h6 hd t
  refine ⟨x, y, ?_⟩
  have eq := congrArg (fun v => (embed p R m v.1, embed p R m v.2)) he
  apply Prod.ext
  · simpa only [grid, raw, refresh, line, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add,
      map_add] using congrArg Prod.fst eq
  · simpa only [grid, raw, refresh, line, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add,
      map_add] using congrArg Prod.snd eq

theorem six (hp : p.Prime) (hp' : 3 < p) : IsUnit (6 : RingP p m) := by
  have h : p.Coprime 6 := by
    rw [show 6 = 2*3 by decide, Nat.coprime_mul_iff_right]
    constructor <;> apply hp.coprime_iff_not_dvd.mpr <;> intro hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
  simpa using (ZMod.isUnit_iff_coprime 6 (p^m)).mpr (h.symm.pow_right _)

theorem directions (hp : p.Prime) (hp' : 3 < p) {c : ℕ} (hc : c.Coprime p)
    {a₀ : ℕ} (ha : a₀.Coprime p) (v : ℕ) (i j : Fin (p^k)) (hn : i ≠ j) (t : RingP p m × RingP p m) :
    ∃ x y, refresh p R m k t =
      line p R m c (root p k a₀ v i) x + line p R m c (root p k a₀ v j) y := by
  have hu (u : ℕ) : IsUnit (root p k a₀ v u : RingP p m) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((root_coprime hp ha k v u).pow_right _)
  exact span ((ZMod.isUnit_iff_coprime c _).mpr (hc.pow_right _))
    (hu i) (hu j) (six hp hp') (diff_dvd hp a₀ v i j hn) t

end Lumen.Energy
