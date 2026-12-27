import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Issue 197. Upper-slope retention at an arbitrary integral scale. -/
namespace Lumen.Retention
open Finset

/-- Keep the original exclusion as well. -/
def keep (R x : ℕ) : Prop := ¬ R ∣ x ∧ Nat.gcd (R^15) x < R^5

instance (R x : ℕ) : Decidable (keep R x) := by unfold keep; infer_instance

theorem no_small {R G q j m d : ℕ} (hr : 4 ≤ R) (hG : R^15 ∣ G)
    (hq : 0 < q) (hq' : q ≤ R^2) (hj : 0 < j) (hj' : j ≤ R^2)
    (hm : keep R m) (hd : keep R d) : ¬ G ∣ q * 3 * j * m * d := by
  intro he
  have hr0 : 0 < R := by omega
  let N := R^15
  have h : N ∣ (q * 3 * j) * Nat.gcd N m * Nat.gcd N d := by
    have hh : Nat.gcd N (q * 3 * j * m * d) = N := Nat.gcd_eq_left (dvd_trans hG he)
    apply dvd_trans (dvd_of_eq hh.symm)
    exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
      (mul_dvd_mul (dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
        (mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _))) (dvd_refl _))
  have p1 : 0 < Nat.gcd N m := Nat.gcd_pos_of_pos_left _ (by unfold N; positivity)
  have p2 : 0 < Nat.gcd N d := Nat.gcd_pos_of_pos_left _ (by unfold N; positivity)
  apply (Nat.not_lt_of_le (Nat.le_of_dvd (by positivity) h))
  calc
    _ ≤ R^2 * 3 * R^2 * R^5 * R^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 3 hq') hj') hm.2.le) hd.2.le
    _ = R^14 * 3 := by ring
    _ < R^14 * R := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = N := by unfold N; ring

private theorem tau_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  let S := a.divisors ×ˢ b.divisors
  have sub : (a*b).divisors ⊆ S.image (fun x => x.1*x.2) := by
    intro k hk
    obtain ⟨i,j,hi,hj,e⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    exact mem_image.mpr ⟨(i,j), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi, ha⟩, Nat.mem_divisors.mpr ⟨hj,hb⟩⟩, e⟩
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_product _ _)))

/-- Multiplication by one prime costs at most 16 on the left. -/
theorem tau (R : ℕ) (hr : 0 < R) : (R^15).divisors.card ≤ R^4 := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases h1 : R = 1
    · simp [h1]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_mul_pos_left hr
    have hk' : k < p*k := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p from hp.two_le) hk
    have hp' := hp.pos
    rw [mul_pow, mul_pow]
    apply (tau_mul _ _ (by positivity) (by positivity)).trans
    apply Nat.mul_le_mul _ (ih k hk' hk)
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    exact Nat.pow_le_pow_left hp.two_le 4

/-- A cover of all bad positive values through R^(k+5). The images
    also contain zero, which covers the zero shift. -/
def cover (R k : ℕ) : Finset ℕ :=
  (range (R^(k+4)+1)).image (fun t => R*t) ∪
  ((R^15).divisors ×ˢ range (R^k+1)).image (fun x => x.1*x.2)

theorem cover_card (R k : ℕ) (hr : 0 < R) : (cover R k).card ≤ 4*R^(k+4) := by
  unfold cover
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_range, card_product, card_range]
  have h1 : 1 ≤ R^k := Nat.one_le_pow _ _ hr
  have h2 : 1 ≤ R^(k+4) := Nat.one_le_pow _ _ hr
  apply (Nat.add_le_add (show R^(k+4)+1 ≤ 2*R^(k+4) by omega)
    (Nat.mul_le_mul (tau R hr) (show R^k+1 ≤ 2*R^k by omega))).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem mem_cover {R x k : ℕ} (hr : 0 < R) (hx : x ≤ R^(k+5))
    (bad : ¬ keep R x) : x ∈ cover R k := by
  unfold cover
  by_cases h : R ∣ x
  · refine mem_union_left _ (mem_image.mpr ⟨x/R, mem_range.mpr ?_, Nat.mul_div_cancel' h⟩)
    apply Nat.lt_succ_of_le
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_div_cancel' h]
    exact hx.trans_eq (by ring)
  · let g := Nat.gcd (R^15) x
    have hg : R^5 ≤ g := le_of_not_gt fun h' => bad ⟨h,h'⟩
    have hdiv : g ∣ x := Nat.gcd_dvd_right _ _
    refine mem_union_right _ (mem_image.mpr ⟨(g,x/g), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
        mem_range.mpr ?_⟩, Nat.mul_div_cancel' hdiv⟩)
    apply Nat.lt_succ_of_le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R^5 by positivity)
    exact (Nat.mul_le_mul_right _ hg).trans
      ((Nat.mul_div_le x g).trans (hx.trans_eq (by ring)))

theorem shift_count {R : ℕ} (hr : 0 < R) :
    ((range (R^25)).filter (fun d => d < R^20 ∨ ¬ keep R d)).card ≤ 5*R^24 := by
  have sub : ((range (R^25)).filter (fun d => d < R^20 ∨ ¬ keep R d)) ⊆
      range (R^20) ∪ cover R 20 := by
    intro d hd
    obtain ⟨h, h'⟩ := mem_filter.mp hd
    exact mem_union.mpr (h'.imp mem_range.mpr (mem_cover hr (mem_range.mp h).le))
  apply (card_le_card sub).trans ((card_union_le _ _).trans _)
  rw [card_range]
  have h1 := cover_card R 20 hr
  have h2 : R^20 ≤ R^24 := Nat.pow_le_pow_right hr (by decide)
  change (cover R 20).card ≤ 4*R^24 at h1
  omega

end Lumen.Retention
