import Starts
import Directions

/- Contributor: Lumen, model GPT-6
   The larger split for the unweighted estimate in C4.36 §3.1. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

abbrev Pair (p H : ℕ) := RingP p H × RingP p H
variable {p H K m r a c v : ℕ}

def small (p H K : ℕ) [NeZero p] (a : Pair p K) : Pair p H :=
  (a.1.val, a.2.val)

section
variable [NeZero p]

theorem transversal (hk : K ≤ H) :
    Function.Injective (small p H K) ∧ covers (grid p H K) (small p H K) := by
  let π := ZMod.castHom (pow_dvd_pow p hk) (RingP p K)
  have back (x : RingP p K) : π (x.val : RingP p H) = x := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have part (x : RingP p H) :
      ∃ t : RingP p H, x = ((π x).val : RingP p H) + (p : RingP p H)^K*t := by
    refine ⟨↑(x.val / p^K), ?_⟩
    simp only [π, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  constructor
  · intro x y he
    apply Prod.ext
    · simpa only [small, back] using congrArg (fun a => π a.1) he
    · simpa only [small, back] using congrArg (fun a => π a.2) he
  · intro w
    refine ⟨(π w.1, π w.2), fun u => ?_⟩
    obtain ⟨s, hs⟩ := part (w.1 + ↑u.1.val)
    obtain ⟨t, ht⟩ := part (w.2 + ↑u.2.val)
    rw [map_add, back] at hs ht
    exact ⟨(s,t), Prod.ext hs ht⟩

end

def atRoot (p m e a v i : ℕ) := a + p^m*(i+p^e*v)

theorem larger_span (hp : p.Prime) (hp' : 3 < p) (hm : 0 < m) (hk : m ≤ K)
    (hc : c.Coprime p) (ha : a.Coprime p)
    (i j : Fin (p^(K-m))) (hn : i ≠ j) (t : Pair p H) :
    ∃ x y, grid p H K t = raw p H c (atRoot p m (K-m) a v i) x +
      raw p H c (atRoot p m (K-m) a v j) y := by
  have hu (u : ℕ) : IsUnit (atRoot p m (K-m) a v u : RingP p H) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hp.coprime_iff_not_dvd.mp ha.symm ((Nat.dvd_add_left
      (dvd_mul_of_dvd_left (dvd_pow_self p hm.ne') (u+p^(K-m)*v))).mp h)
  refine rawSpan ((ZMod.isUnit_iff_coprime c _).mpr (hc.pow_right _))
    (hu _) (hu _) (six hp hp') ?_ t
  have aux (x y : Fin (p^(K-m))) (hlt : x < y) :
      ((atRoot p m (K-m) a v y : RingP p H) - atRoot p m (K-m) a v x) ∣
        (p : RingP p H)^K := by
    have hl : x.val < y.val := hlt
    have he : (atRoot p m (K-m) a v y : RingP p H) - atRoot p m (K-m) a v x =
        (p : RingP p H) * (↑(p^(m-1)*(y.val-x.val) : ℕ) : RingP p H) := by
      unfold atRoot
      rw [Nat.cast_mul (p^(m-1)), Nat.cast_sub hl.le]
      push_cast
      rw [show (p : RingP p H)^m = p * (p : RingP p H)^(m-1) by
        rw [← pow_succ', Nat.sub_add_cancel hm]]
      ring
    rw [he]
    refine gap hp (Nat.mul_pos (Nat.pow_pos hp.pos) (by omega)) ?_
    calc
      _ < p^(m-1)*p^(K-m) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp.pos)
      _ ≤ p^K := by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
  rcases lt_or_gt_of_ne hn with h|h
  · exact aux i j h
  · rw [← neg_dvd, neg_sub]
    exact aux j i h

def top (p H r c y : ℕ) : Pair p H :=
  (↑(c*y^2/p^r), ↑(c*y^3/p^r))

theorem high_line [NeZero p] (hr : H ≤ r) (x c : ℕ) (z : RingP p H) :
    top p H r c (x+p^r*z.val) = top p H r c x + raw p H c x z := by
  have h (u t q : ℕ) :
      (↑((u + p^r*(t + p^r*q))/p^r) : RingP p H) = ↑(u/p^r) + ↑t := by
    have hz : (p : RingP p H)^r = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow _ hr
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (NeZero.pos p))]
    push_cast
    rw [hz, zero_mul, add_zero]
  apply Prod.ext
  · change (↑(c*(x+p^r*z.val)^2/p^r) : RingP p H) =
      ↑(c*x^2/p^r) + c*(2*x*z)
    rw [show c*(x+p^r*z.val)^2 =
      c*x^2 + p^r*(c*(2*x*z.val) + p^r*(c*z.val^2)) by ring, h]
    push_cast
    rw [ZMod.natCast_zmod_val]
  · change (↑(c*(x+p^r*z.val)^3/p^r) : RingP p H) =
      ↑(c*x^3/p^r) + c*(3*x^2*z)
    rw [show c*(x+p^r*z.val)^3 = c*x^3 + p^r*(c*(3*x^2*z.val) +
      p^r*(c*(3*x*z.val^2+p^r*z.val^3))) by ring, h]
    push_cast
    rw [ZMod.natCast_zmod_val]

end Lumen.Energy
