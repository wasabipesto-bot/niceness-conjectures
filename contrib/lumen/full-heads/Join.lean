import Pinned
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   No endpoint-stability hypothesis. See extract.sh for the imported declarations. -/
namespace Lumen.Full
open Niceness

def leftWord (b x s : ℕ) : List ℕ :=
  ((Nat.digits b ((x*b^s)^2)).reverse.take s) ++
  ((Nat.digits b ((x*b^s)^3)).reverse.take s)

def low (b y s : ℕ) : List ℕ :=
  lowDigits b (y^2) s ++ lowDigits b (y^3) s

theorem common_sub (b u v s : ℕ) :
    (commonTop b u v s).Sublist ((Nat.digits b u).reverse.take s) := by
  unfold commonTop
  split
  · rename_i h
    have hlen : (Nat.digits b u).reverse.length ≤ (Nat.digits b v).reverse.length := by
      unfold len at h
      simpa only [List.length_reverse] using h.le
    have hp := List.takeWhile_prefix
      (l := (Nat.digits b u).reverse.zip (Nat.digits b v).reverse)
      (fun q => decide (q.1 = q.2))
    have hm := hp.map Prod.fst
    rw [List.map_fst_zip hlen] at hm
    exact (hm.take s).sublist
  · exact List.nil_sublist _

theorem dig_eq {b a c k i : ℕ} (h : a ≡ c [MOD b^k]) (hi : i < k) :
    dig b a i = dig b c i := by
  have e : a % (b^i*b) = c % (b^i*b) := by
    rw [← pow_succ]
    exact h.of_dvd (pow_dvd_pow b hi)
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self c, e]

theorem forced_sub {b x y s : ℕ} (hs : rootLen b / 2 = s) :
    (forcedDigits b x y).Sublist (low b y s ++ leftWord b x s) := by
  have he : x*b^s+y ≡ y [MOD b^s] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  have hlo (k : ℕ) : lowDigits b ((x*b^s+y)^k) s = lowDigits b (y^k) s := by
    apply List.map_congr_left
    intro i hi
    exact dig_eq (he.pow k) (List.mem_range.mp hi)
  unfold forcedDigits
  simp only [hs, hlo, low, leftWord, List.append_assoc]
  exact (List.Sublist.refl _).append ((List.Sublist.refl _).append
    ((common_sub _ _ _ _).append (common_sub _ _ _ _)))

/-- Family G, with no restrictions on the cofactors. -/
theorem family_cube {P Q b s x y : ℕ}
    (hb : b = P*Q) (hx : P^(2*s) ∣ x) (hy : Q^s ∣ y) :
    (x*b^s + y)^3 ≡ y^3 [MOD b^(2*s+s)] := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [hb, mul_pow, two_mul, pow_add P, mul_pow, pow_add P, pow_add Q, pow_add Q]
  have e (p q : ℕ) :
      (p*p*u*(p*q)+q*v)^3 = (p*p*p*(q*q*q)) *
        (p^6*u^3 + 3*p^3*u^2*v + 3*u*v^2) + (q*v)^3 := by ring
  rw [e]
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

theorem same_window {P Q b s x y : ℕ}
    (hb : b = P*Q) (hL : rootLen b = 2*s)
    (hx : P^(2*s) ∣ x) (hy : Q^s ∣ y) :
    joinWindow b x y = joinWindow b 0 y := by
  unfold joinWindow
  have hs : rootLen b / 2 = s := by omega
  simp only [hs, zero_mul, zero_add]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact dig_eq (family_cube hb hx hy) (by omega)

theorem join_of_left {P Q b s x y : ℕ}
    (hb : b = P*Q) (hL : rootLen b = 2*s)
    (hx : P^(2*s) ∣ x) (hy : Q^s ∣ y)
    (ha : x*b^s+y ∈ A b)
    (hn : (low b y s ++ leftWord b x s).Nodup)
    (hw : ∀ d ∈ low b y s ++ leftWord b x s, d ∉ joinWindow b 0 y) :
    JoinPasses b x y := by
  have hs : rootLen b / 2 = s := by omega
  have hf := forced_sub (x := x) (y := y) hs
  refine ⟨by rwa [hs], hf.nodup hn, ?_⟩
  rw [same_window hb hL hx hy]
  exact fun d hd => hw d (hf.subset hd)

end Lumen.Full
