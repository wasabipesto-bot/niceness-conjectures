import WCReserve

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WideCount
open Finset Real Lumen.UniformTransfer Lumen.Endpoint Lumen.CleanStep
open scoped Classical
variable {b n i k d T s : ℕ} {N ξ c γ M δ : ℝ} {Z : Finset ℕ}

/-- A recurrence on an arbitrary common sample. No interval hypothesis. -/
def increments (b n T d : ℕ) (γ M : ℝ) (f : ℕ → ℝ) :=
  ∀ i, T < i → i ≤ d →
    |f i - factor b n (i-1) * f (i-1)| ≤ M * (4^i * Redraw.cost b i γ)

theorem transfer {f : ℕ → ℝ} (hb : 2 ≤ b) (hr : room b n d)
    (hγ : 0 < γ) (hM : 0 < M) (hg : startBase γ ≤ b)
    (ht : ⌈(100:ℝ)/γ⌉₊ ≤ T) (hd : T ≤ d) (ha : increments b n T d γ M f) :
    |f d / normalizer b n d - f T / normalizer b n T| ≤ 2*M*C/(b:ℝ)^25 := by
  obtain ⟨hq,hs,_⟩ := ratio_bounds hb hγ hg
  let g := fun i => (f i / normalizer b n i) / M
  have hinc (i : ℕ) (hi : T < i) (hid : i ≤ d) :
      |g i - g (i-1)| ≤ C * ratio b γ ^ i := by
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM,mul_comm _ M]
    exact normalize_step hb (shrink hr hid) (by omega) (ha i hi hid)
  have h := accumulate g hq hs hd hinc
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) C_pos.le
  have h1 := (le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg hq (d+1)))).trans h
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (rate hb hγ hg
    (ht.trans (Nat.le_succ _))) hp)
  unfold g at h2
  rw [← sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM] at h2
  exact h2.trans_eq (by ring)

/-- C4.97's ordinary transfer on [1/2,3/4), for every alphabet with room. -/
theorem original (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) (hr : room b (#Z) d) (h : startBase γ ≤ b) :
    let T := ⌈(100:ℝ)/γ⌉₊
    |A b d Z N ξ / normalizer b (#Z) d - A b T Z N ξ / normalizer b (#Z) T| ≤
      2*C/(b:ℝ)^25 := by
  let : NeZero b := ⟨by omega⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hstep : increments b (#Z) ⌈(100:ℝ)/γ⌉₊ d γ 1 (fun i => A b i Z N ξ) := by
    intro i hi hid
    dsimp only [A]
    rw [← prob_eq hp,← prob_eq hp,one_mul]
    exact CleanStep.step hb hc hγ hgap hi.le hid hdb hN ξ hz
  simpa only [mul_one] using transfer hb hr hγ zero_lt_one h le_rfl hd hstep

end Lumen.WideCount
end
