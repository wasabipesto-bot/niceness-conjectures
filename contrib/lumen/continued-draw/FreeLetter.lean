import Both

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

/-- A legal history with room for h more letters in every bin, ignoring the cap. -/
def room (d : Path p R) (n h : ℕ) : Prop :=
  legal d n ∧ ∀ c, used d n c + h ≤ available p R c

def rate (d : Path p R) (n : ℕ) (x : Letter p R) : ℝ :=
  let c := offset p R x
  if fresh d n x then (p:ℝ) / ↑(available p R c - used d n c) else 0

def under (d : Path p R) (n : ℕ) := ∀ c, used d n c ≤ p/2

theorem start_room {d : Path p R} {h : ℕ} (hd : legal d n) (hs : under d n)
    (hp : p/2 + h + 1 ≤ p) : room d n h := by
  refine ⟨hd, fun c => ?_⟩
  have := hs c
  unfold available
  split <;> omega

theorem room_eq {d e : Path p R} {h : ℕ} (he : agree d e n) :
    room d n h ↔ room e n h := by
  simp only [room, legal_eq he, used_eq he]

theorem rate_eq {d e : Path p R} (h : agree d e n) (x : Letter p R) :
    rate d n x = rate e n x := by
  have he : fresh d n x ↔ fresh e n x := by
    unfold fresh
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [h i hi]
  simp only [rate, he, used_eq h]

theorem rate_nonneg (d : Path p R) (n : ℕ) (x : Letter p R) : 0 ≤ rate d n x := by
  unfold rate
  dsimp only
  split <;> positivity

theorem room_next {d : Path p R} {h : ℕ} (hd : room d n (h+1)) (hx : rate d n (d n) ≠ 0) :
    room d (n+1) h := by
  have e : fresh d n (d n) := by
    by_contra he
    simp [rate,he] at hx
  refine ⟨legal_succ.mpr ⟨hd.1,e⟩,fun c => ?_⟩
  rw [next_count]
  have := hd.2 c
  split <;> omega

theorem spare_lower {d : Path p R} {h : ℕ} (hd : room d n h) (c : Fin R) :
    h ≤ #(spare d n c) := by
  rw [remaining hd.1]
  have := hd.2 c
  omega

theorem uniform_letter {d : Path p R} (hd : legal d n) (w : DigitWord p R m)
    (hk : k < m) (a : Fin p) :
    let z := digit (shift w k a.val) k
    let c := bin w k
    rate d n z / p = if z ∈ spare d n c then 1 / (#(spare d n c) : ℝ) else 0 := by
  dsimp only
  have hb : digit (shift w k a.val) k ∈ binSet p R (bin w k) :=
    mem_filter.mpr ⟨mem_univ _, same_bin w hk a.val⟩
  rw [remaining hd]
  unfold bin at hb
  simp only [rate, spare, mem_filter, hb, true_and, same_bin _ hk, bin]
  have hp := NeZero.pos p
  split
  · rw [div_right_comm,div_self (by positivity : (p:ℝ) ≠ 0)]
  · simp

theorem rate_average (hc : p.Coprime R) {d : Path p R} {h : ℕ} (hd : room d n (h+1))
    (w : DigitWord p R m) (hk : k < m) :
    (𝔼 a : Fin p, rate d n (digit (shift w k a.val) k)) = 1 := by
  let c := bin w k
  let f := fun a : Fin p => digit (shift w k a.val) k
  have hi : Set.InjOn f (↑(univ : Finset (Fin p)) : Set (Fin p)) := (distinct hc w hk).injOn
  have hs : (∑ a : Fin p, rate d n (f a) / p) =
      ∑ z ∈ binSet p R c, if z ∈ spare d n c then 1 / (#(spare d n c) : ℝ) else 0 := by
    unfold c bin
    rw [← full_bin hc w hk, sum_image hi]
    exact sum_congr rfl fun a _ => uniform_letter hd.1 w hk a
  have hpos : 0 < #(spare d n c) := Nat.lt_of_succ_le (by have := spare_lower hd c; omega)
  have sub : spare d n c ⊆ binSet p R c := filter_subset _ _
  simp only [div_eq_mul_inv] at hs
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_eq_mul_inv,sum_mul,hs,
    sum_ite_mem, inter_eq_right.mpr sub, sum_const,nsmul_eq_mul,
    one_mul,mul_inv_cancel₀ (by positivity)]

omit [NeZero p] in
theorem growth (d : Path p R) {j : ℕ} (hj : j ≤ n) (s : Fin R) :
    used d n s ≤ used d j s + (n-j) := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [next_count]
    split <;> omega

/-- Quantitative version for §5.1. The earlier cap is checked only at j. -/
theorem third {d : Path p R} {j l : ℕ} (hj : j ≤ n) (hn : n < j+2*l)
    (hs : under d j) (hd : legal d n) (hp : 3*(p/2 + 2*l) ≤ 2*p) (s : Fin R) :
    p ≤ 3 * #(spare d n s) := by
  rw [remaining hd]
  have := hs s
  have := growth d hj s
  unfold available
  split <;> omega

theorem at_most_three {d : Path p R} {j l : ℕ} (hj : j ≤ n) (hn : n < j+2*l)
    (hs : under d j) (hd : legal d n) (hp : 3*(p/2 + 2*l) ≤ 2*p) (x : Letter p R) :
    rate d n x ≤ 3 := by
  have h := third hj hn hs hd hp (offset p R x)
  rw [remaining hd] at h
  have hpos := NeZero.pos p
  have e : 0 < available p R (offset p R x) - used d n (offset p R x) := by omega
  dsimp only [rate]
  split
  · apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast h
  · norm_num

end Lumen.Continue
end
