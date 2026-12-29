import DrawStep
import ViaDraw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

open Lumen.Law Lumen.Adjacent
open Lumen.Energy (Words words)

variable {p R i j k n m r r' m' k' c c' : ℕ} [NeZero p] [NeZero R]
variable {s a₀ : ℕ}

/-- Original weighted root expectations, before projection. -/
def originalSum (i m c a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) : ℝ :=
  ∑ x : Slot p R n s,
    (observed p R (i-m) m c a₀ (payoff (Z x.2) i (sign t x.1))).re

/-- i is the shorter depth. The sum keeps the signs inside each expectation. -/
def changes (i m c a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) : ℝ :=
  ∑ x : Slot p R n s, 𝔼 a : Fin (p^(i-n-1)),
    contribution (Z x.2) (i+1-m) m (m-(n+1)) n c (a₀+p*a.val) (sign t x.1)

theorem with_errors {a b u v : ℂ} {d : ℝ} (h : (u-v).re ≤ d) :
    a.re - b.re ≤ d + ‖a-u‖ + ‖b-v‖ := by
  have e := Complex.re_le_norm (a-u)
  have e' := Complex.re_le_norm (-(b-v))
  rw [Complex.sub_re] at e h
  rw [norm_neg, Complex.neg_re, Complex.sub_re] at e'
  linarith

theorem slot_step (hc : p.Coprime R) (hp : p/2+2*(n+1)+1 ≤ p)
    (hm : n+1 ≤ m) (hu : m ≤ i+1) (hm' : n ≤ m') (hu' : m' ≤ i)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hi' : R^i*c' ≡ 1 [MOD p^i])
    (a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) (x : Slot p R n s) :
    (observed p R (i+1-m) m c a₀ (payoff (Z x.2) (i+1) (sign t x.1))).re -
    (observed p R (i-m') m' c' a₀ (payoff (Z x.2) i (sign t x.1))).re ≤
      (𝔼 a : Fin (p^(i-n-1)), contribution (Z x.2) (i+1-m) m (m-(n+1)) n c
        (a₀+p*a.val) (sign t x.1)) +
      ‖pairedGap (i+1) m (n+1) c a₀ t Z x‖ + ‖pairedGap i m' n c' a₀ t Z x‖ := by
  have h := draw_step (r := i+1-m) (k := m-(n+1)) (r' := i-m') (k' := m'-n)
    (m := m) (m' := m') (n := n) (c := c) (c' := c')
    hc (by omega) (by omega) (by omega) hp
    (by rwa [Nat.sub_add_cancel hu]) (by rwa [Nat.sub_add_cancel hu']) a₀ (Z x.2) (sign t x.1)
  rw [show i+1-m+(m-(n+1))+n = i by omega,show i+1-m+(m-(n+1)) = i-n by omega] at h
  exact with_errors h

/-- The two error sums are exactly those of C4.48, each with the
    depth, inverse, width and refresh length used for its own centre. -/
theorem signed_step (hc : p.Coprime R) (hp : p/2+2*(n+1)+1 ≤ p)
    (hm : n+1 ≤ m) (hu : m ≤ i+1) (hm' : n ≤ m') (hu' : m' ≤ i)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hi' : R^i*c' ≡ 1 [MOD p^i])
    (a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) :
    originalSum (i+1) m c a₀ t Z - originalSum i m' c' a₀ t Z ≤
      changes i m c a₀ t Z + (∑ x, ‖pairedGap (i+1) m (n+1) c a₀ t Z x‖) +
        ∑ x, ‖pairedGap i m' n c' a₀ t Z x‖ := by
  unfold originalSum changes
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun x _ => slot_step hc hp hm hu hm' hu' hi hi' a₀ t Z x

/-- Both projection errors included at the scale of the shorter depth. -/
def Estimate (i m m' c c' a₀ N : ℕ) (t : ℝ) (Z : Tests p R n s) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ E^N ≤ 1 / (p:ℝ)^i ∧
    originalSum (i+1) m c a₀ t Z ≤ originalSum i m' c' a₀ t Z + changes i m c a₀ t Z + 2*E

theorem combine {N : ℕ} (hc : p.Coprime R) (hp : p/2+2*(n+1)+1 ≤ p)
    (hm : n+1 ≤ m) (hu : m ≤ i+1) (hm' : n ≤ m') (hu' : m' ≤ i)
    (hi : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hi' : R^i*c' ≡ 1 [MOD p^i])
    (a₀ : ℕ) (t : ℝ) (Z : Tests p R n s)
    (el : (∑ x, ‖pairedGap (i+1) m (n+1) c a₀ t Z x‖)^N ≤ 1 / (p:ℝ)^(i+1))
    (es : (∑ x, ‖pairedGap i m' n c' a₀ t Z x‖)^N ≤ 1 / (p:ℝ)^i) :
    Estimate i m m' c c' a₀ N t Z := by
  let L := ∑ x, ‖pairedGap (i+1) m (n+1) c a₀ t Z x‖
  let S := ∑ x, ‖pairedGap i m' n c' a₀ t Z x‖
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have h2 : 0 < (p:ℝ) := by linarith
  refine ⟨max L S, le_trans (show 0 ≤ L from sum_nonneg fun _ _ => norm_nonneg _) (le_max_left _ _),?_,?_⟩
  · rcases max_choice L S with e | e
    · rw [e]
      exact el.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ h1 (Nat.le_succ i)))
    · rwa [e]
  · have h := signed_step hc hp hm hu hm' hu' hi hi' a₀ t Z
    change _ ≤ _ + L + S at h
    linarith only [h,le_max_left L S,le_max_right L S]

omit [NeZero p] [NeZero R] in
theorem depth_succ (hd : Depth p i) : Depth p (i+1) :=
  le_trans hd (by exact_mod_cast Nat.le_succ i : (i:ℝ) ≤ ↑(i+1:ℕ))

omit [NeZero p] [NeZero R] in
theorem space {N D : ℕ} (hp : 0 < p) (hn : 1 ≤ N) (he : n+1 ≤ D)
    (h : Ready p N D) : p/2+2*(n+1)+1 ≤ p := by
  have h₁ : (4:ℝ)*D ≤ p-1 := by
    apply le_trans _ (Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)))
    unfold Ready at h
    have ht : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) D)]
  have h₂ : 4*D+1 ≤ p := by exact_mod_cast (show (4:ℝ)*D+1 ≤ p by linarith)
  omega

theorem fixed_estimate {K : ℝ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hs : s ≤ p*R) (hi : 2*(i+1) ≤ p*R) (hd : Depth p i) (h : Ready p 1 (9*(800+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100) (Z : Tests p R 800 s) (u : ℕ) :
    Estimate i ((i+1)/100) (i/100) c c' a₀ 1000 (temperature p (p*R) s u K) Z := by
  have hu : 160900 ≤ i := le_trans (by decide) (room (by decide) h hd).2
  refine combine hc (space hp.pos le_rfl (by decide) h) (by omega) (Nat.div_le_self _ _)
    (by omega) (Nat.div_le_self _ _) hv hv' a₀ _ Z ?_ ?_
  · exact signed_original hp hp' ha ha' hc hR hs hi (depth_succ hd) h
      (by decide) le_rfl hv hk hk' Z u
  · exact signed_original hp hp' ha ha' hc hR hs (by omega) hd h
      (by decide) (by decide) hv' hk hk' Z u

theorem variable_estimate {K : ℝ} {A : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : a₀.Coprime p) (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hs : s ≤ p*R) (hi : 2*(i+1) ≤ p*R) (hd : Depth p i)
    (h : Ready p (A+1) ((A+1)*(block A+46)))
    (hv : R^(i+1)*c ≡ 1 [MOD p^(i+1)]) (hv' : R^i*c' ≡ 1 [MOD p^i])
    (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100) (Z : Tests p R (block A) s) (u : ℕ) :
    Estimate i ((i+1)/(100*(A+1))) (i/(100*(A+1))) c c' a₀ (1000*(A+1))
      (temperature p (p*R) s u K) Z := by
  have e := large hd h (show block A ≤ block A+1 by omega)
  have e' := large (depth_succ hd) h (le_refl (block A+1))
  have hd' : block A+1 ≤ (A+1)*(block A+46) := by nlinarith
  refine combine hc (space hp.pos (by omega) hd' h) (by omega) (Nat.div_le_self _ _)
    (by omega) (Nat.div_le_self _ _) hv hv' a₀ _ Z ?_ ?_
  · exact signed_variable hp hp' ha ha' hc hR hs hi (depth_succ hd) h
      (by omega) le_rfl hv hk hk' Z u
  · exact signed_variable hp hp' ha ha' hc hR hs (by omega) hd h
      (by unfold block; omega) (by omega) hv' hk hk' Z u

end Lumen.Moving
end
