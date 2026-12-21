import NicenessConjectures.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6 -/
open Niceness Finset

namespace Lumen.Tail

def letters (b n k : ℕ) :=
  lowDigits b (n^2) k ++ lowDigits b (n^3) k

def tree (b k : ℕ) :=
  (Finset.range (b^k)).filter fun n => (letters b n k).Nodup

lemma stable (b k m n : ℕ) (h : m ≡ n [MOD b^k]) :
    letters b m k = letters b n k := by
  have aux (e : ℕ) : lowDigits b (m^e) k = lowDigits b (n^e) k := by
    apply List.map_congr_left
    intro i hi
    have hdiv : b^i*b ∣ b^k := by
      rw [← pow_succ]
      exact pow_dvd_pow _ (List.mem_range.mp hi)
    have he : m^e % (b^i*b) = n^e % (b^i*b) := (h.pow e).of_dvd hdiv
    unfold dig
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, he]
  unfold letters
  rw [aux 2, aux 3]

lemma extend (b n k : ℕ) (h : (letters b n (k+1)).Nodup) :
    (letters b n k).Nodup ∧ dig b (n^2) k ∉ letters b n k := by
  unfold letters lowDigits at *
  rw [List.range_succ, List.map_append, List.map_append] at h
  simp only [List.map_singleton, List.nodup_append, List.mem_append, List.mem_singleton] at *
  grind

lemma used (b n k : ℕ) (hb : 0 < b) : (letters b n k).toFinset ⊆ range b := by
  intro x hx
  simp only [letters, lowDigits, List.mem_toFinset, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> exact mem_range.mpr (Nat.mod_lt _ hb)

lemma unit (b n k : ℕ) (hk : 1 ≤ k) (h : (letters b n k).Nodup) :
    ¬b ∣ n := by
  intro hd
  have zero (e : ℕ) (he : 1 ≤ e) : 0 ∈ lowDigits b (n^e) k := by
    refine List.mem_map.mpr ⟨0,List.mem_range.mpr hk,?_⟩
    simpa [dig] using Nat.mod_eq_zero_of_dvd (hd.trans (dvd_pow_self n (by omega : e ≠ 0)))
  exact (List.nodup_append.mp h).2.2 _ (zero 2 (by decide)) _ (zero 3 (by decide)) rfl

lemma next (b p t i : ℕ) (hb : 0 < b) (hi : 1 ≤ i) :
    dig b ((p+b^i*t)^2) i = (p^2 / b^i + 2*p*t) % b := by
  have he : (p+b^i*t)^2 = p^2 + (2*p*t+t^2*b^i)*b^i := by ring
  have hd : b ∣ t^2*b^i := dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
  unfold dig
  rw [he,Nat.add_mul_div_right _ _ (by positivity), ← add_assoc]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hd) |>.trans (by rw [add_zero])

lemma fork {b i p : ℕ} (hb : b.Prime) (h3 : 3 ≤ b) (hi : 1 ≤ i)
    (hp : p ∈ tree b i) :
    #((tree b (i+1)).filter fun n => n % b^i = p) ≤ b - 2*i := by
  obtain ⟨-,nd⟩ := mem_filter.mp hp
  have co : b.Coprime (2*p) := by
    rw [hb.coprime_iff_not_dvd, hb.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) h3, unit _ _ _ hi nd⟩
  have hc : #(range b \ (letters b p i).toFinset) = b - 2*i := by
    rw [card_sdiff_of_subset (used b p i hb.pos), card_range, List.toFinset_card_of_nodup nd]
    simp [letters, lowDigits, two_mul]
  rw [← hc]
  apply card_le_card_of_injOn (fun n => dig b (n^2) i)
  · intro n hn
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    have eq := stable b i n p (by rw [← hnp]; exact (Nat.mod_mod n _).symm)
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb.pos),?_⟩
    rw [List.mem_toFinset, ← eq]
    exact (extend _ _ _ (mem_filter.mp hn).2).2
  · intro n hn m hm he
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    obtain ⟨hm,hmp⟩ := mem_filter.mp hm
    have small (x) (hx : x ∈ tree b (i+1)) : x/b^i < b :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        rw [mul_comm, ← pow_succ]
        exact mem_range.mp (mem_filter.mp hx).1)
    have decomp (x) (hx : x % b^i = p) : x = p + b^i*(x/b^i) := by
      rw [← hx,Nat.mod_add_div]
    have fx (x) (hx : x % b^i = p) :
        dig b (x^2) i = (p^2 / b^i + 2*p*(x/b^i)) % b := by
      rw [← next _ _ _ _ hb.pos hi, ← decomp x hx]
    change dig b (n^2) i = dig b (m^2) i at he
    rw [fx n hnp, fx m hmp] at he
    have hz : n/b^i ≡ m/b^i [MOD b] :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' (p^2/b^i) he)
    have hnm := hz.eq_of_lt_of_lt (small n hn) (small m hm)
    exact (decomp n hnp).trans (by rw [hnm, ← decomp m hmp])


lemma atOne (b : ℕ) (h3 : 3 ≤ b) : #(tree b 1) ≤ b - 2 := by
  have c : #(range b \ range 2) = b - 2 := by
    rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]
  rw [← c]
  apply card_le_card
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  refine mem_sdiff.mpr ⟨by simpa using hn, ?_⟩
  intro e
  have : n < 2 := mem_range.mp e
  have he : n^2 = n^3 := by rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> decide
  exact (List.nodup_append.mp h).2.2 (dig b (n^2) 0)
    (List.mem_map.mpr ⟨0,by decide,rfl⟩) (dig b (n^3) 0)
    (List.mem_map.mpr ⟨0,by decide,rfl⟩) (by rw [he])

lemma total {b i : ℕ} (hb : b.Prime) (h3 : 3 ≤ b) (hi : 1 ≤ i) :
    #(tree b (i+1)) ≤ #(tree b i) * (b-2*i) := by
  have keep : ∀ n ∈ tree b (i+1), n % b^i ∈ tree b i := by
    intro n hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hb.pos _)),?_⟩
    rw [stable b i (n%b^i) n (Nat.mod_mod _ _)]
    exact (extend _ _ i (mem_filter.mp hn).2).1
  have h := sum_card_fiberwise_eq_card_filter (tree b (i+1)) (tree b i) (fun n => n % b^i)
  rw [filter_true_of_mem keep] at h
  rw [← h]
  exact (sum_le_sum (fun p hp => fork hb h3 hi hp)).trans (by simp)

/-- P1 for tails. Natural subtraction makes the result true beyond the alphabet limit. -/
theorem prime_tree {b : ℕ} (hb : b.Prime) (h3 : 3 ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    #(tree b k) ≤ (b-2)*∏ j ∈ range (k-1), (b-2*(j+1)) := by
  induction k with
  | zero => omega
  | succ i ih =>
    by_cases hi : 1 ≤ i
    · rw [Nat.succ_sub_one, ← Nat.sub_add_cancel hi, prod_range_succ, ← mul_assoc]
      simp only [Nat.sub_add_cancel hi]
      exact (total hb h3 hi).trans (Nat.mul_le_mul_right _ (ih hi))
    · have : i = 0 := by omega
      subst i
      simpa using atOne b h3

lemma headDigits {b n k : ℕ} (hb : 2 ≤ b) (h : k ≤ (Nat.digits b n).length) :
    (lowDigits b n k).Sublist (Nat.digits b n) := by
  suffices eq : lowDigits b n k = (Nat.digits b n).take k by
    rw [eq]
    exact List.take_sublist _ _
  apply List.ext_getElem (by simp [lowDigits, min_eq_left h])
  intro i hi hi'
  have u : i < (Nat.digits b n).length := by simp [lowDigits] at hi; omega
  unfold lowDigits at hi ⊢
  rw [List.getElem_map,List.getElem_range,List.getElem_take]
  unfold dig
  rw [← Nat.getD_digits n i hb,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u]
  rfl

lemma inside {b n : ℕ} (hb : 2 ≤ b) (hn : n ∈ I b) (nice : Nice b n) :
    n ∈ tree b (rootLen b) := by
  obtain ⟨hn,hlen⟩ := mem_filter.mp hn
  change n ∈ range (b ^ ((b-2)/(2+3)+1)) at hn
  unfold len at hlen
  have pos : 0 < n := by
    by_contra! hn0
    simp [show n = 0 by omega] at hlen
    omega
  have hsq : rootLen b ≤ (Nat.digits b (n^2)).length := by
    by_contra! h
    set k := (Nat.digits b (n^2)).length
    have h2 : n^2 < b^k := (Nat.digits_length_le_iff hb _).mp le_rfl
    have h3 : n^3 < b^(k*2) := by
      rw [pow_mul]
      calc
        _ ≤ (n^2)^2 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right pos (by decide)
        _ < _ := Nat.pow_lt_pow_left h2 (by decide)
    have hc := (Nat.digits_length_le_iff hb _).mpr h3
    unfold rootLen at h
    omega
  have hcube := hsq.trans (Nat.le_length_digits_le b _ _ (Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)))
  apply mem_filter.mpr
  refine ⟨?_,?_⟩
  · unfold rootLen
    rwa [show (b+3)/5 = (b-2)/(2+3)+1 by omega]
  · unfold Nice word at nice
    exact (nice.symm.nodup List.nodup_range).sublist
      ((headDigits hb hsq).append (headDigits hb hcube))

theorem prime_nice {b : ℕ} (hb : b.Prime) (h3 : 3 ≤ b) :
    #((I b).filter (Nice b)) ≤ (b-2)*∏ j ∈ range (rootLen b - 1), (b-2*(j+1)) := by
  apply le_trans _ (prime_tree hb h3 (rootLen b) (by unfold rootLen; omega))
  apply card_le_card
  intro n hn
  exact inside hb.two_le (mem_filter.mp hn).1 (mem_filter.mp hn).2

#print axioms prime_tree
#print axioms prime_nice
end Lumen.Tail

namespace Lumen.Tail

theorem level_one {b : ℕ} (hb : b.Prime) (h3 : 3 ≤ b) :
    #(tree b 1) = b-2 := by
  apply Nat.le_antisymm (atOne b h3)
  have c : #(range b \ range 2) = b-2 := by
    rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]
  rw [← c]
  apply card_le_card
  intro n hn
  obtain ⟨h,h'⟩ := mem_sdiff.mp hn
  rw [mem_range] at h h'
  refine mem_filter.mpr ⟨by simpa,?_⟩
  simp [letters,lowDigits,List.range_succ,dig]
  intro he
  have co := hb.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < n) h)
  have hc : b.Coprime (n^2) := co.pow_right _
  have eq : n^2*1 ≡ n^2*n [MOD b] := by
    rw [mul_one, ← pow_succ]
    exact he
  have := (Nat.ModEq.cancel_left_of_coprime hc eq).eq_of_lt_of_lt hb.one_lt h
  omega

theorem square_digit {b i r J c H : ℕ} (hb : 0 < b) (hs : J^2 = b^i * H)
    (hl : 2*r*J = b^i*c) (u : ℕ) :
    dig b ((r+J*u)^2) i = (r^2/b^i + (c*u+H*u^2)) % b := by
  have he : (r+J*u)^2 = r^2 + (c*u+H*u^2)*b^i := by
    calc
      _ = r^2 + 2*r*J*u + J^2*u^2 := by ring
      _ = _ := by rw [hl, hs]; ring
  rw [dig,he,Nat.add_mul_div_right _ _ (by positivity)]

theorem grouped {b i r J c H u v : ℕ} (hb : 0 < b)
    (hs : J^2 = b^i * H) (hl : 2*r*J = b^i*c)
    (co : ∀ z, b.Coprime (c+H*z)) (hu : u < b) (hv : v < b)
    (he : dig b ((r+J*u)^2) i = dig b ((r+J*v)^2) i) : u = v := by
  rw [square_digit hb hs hl, square_digit hb hs hl] at he
  have h : c*u+H*u^2 ≡ c*v+H*v^2 [MOD b] :=
    Nat.ModEq.add_left_cancel' (r^2/b^i) he
  have heq : (c+H*(u+v))*u ≡ (c+H*(u+v))*v [MOD b] := by
    convert h.add_right (H*u*v) using 1 <;> ring
  exact (Nat.ModEq.cancel_left_of_coprime (co _) heq).eq_of_lt_of_lt hu hv

#print axioms level_one
#print axioms grouped
end Lumen.Tail

-- Audit the two exported bounds against the unrepackaged digit definitions.
example {b k : ℕ} (hb : b.Prime) (h5 : 5 ≤ b) (hk : 1 ≤ k) (_ : k ≤ (b-1)/2) :
    #((range (b^k)).filter fun n =>
      (lowDigits b (n^2) k ++ lowDigits b (n^3) k).Nodup) ≤
        (b-2)*∏ j ∈ range (k-1), (b-2*(j+1)) :=
  Lumen.Tail.prime_tree hb (by omega) k hk

example {b : ℕ} (hb : b.Prime) (h5 : 5 ≤ b) :
    #((Niceness.I b).filter (Niceness.Nice b)) ≤
      (b-2)*∏ j ∈ range (Niceness.rootLen b-1), (b-2*(j+1)) :=
  Lumen.Tail.prime_nice hb (by omega)
