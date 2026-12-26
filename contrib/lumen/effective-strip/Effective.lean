import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6. Quantitative implications for #179. -/
namespace Lumen.Effective

/-- Budget for the mass of the cover in §3. -/
theorem coverMass {u : ℝ} (hu : (2:ℝ)^40 ≤ u) {j j₀ : ℕ} (hj : j ≤ 48000) :
    1/160 < 1/80 - ((j-j₀:ℕ):ℝ)/u := by
  have h : ((j-j₀:ℕ):ℝ) ≤ 48000 := by exact_mod_cast (show j-j₀ ≤ 48000 by omega)
  have hp : 0 < u := by linarith
  have he : ((j-j₀:ℕ):ℝ)/u < 1/160 := by
    rw [div_lt_iff₀ hp]
    linarith
  linarith

/-- In §3 the gap, multiple-group and single-group alternatives
are given by the geometric bounds. For the last two, convert the
constants to one extra power of u, and use the largest exponent.
This proves the iteration conditional on those input estimates. -/
theorem noCover (cover : ℕ → Prop) (a : ℝ) (ha : a ≤ 48005)
    (j₀ : ℕ) (hstart : (a ≤ 47993 ∧ j₀ = 0) ∨ j₀ = 24)
    (hcount : ∀ j : ℕ, j ≤ 48000 → cover j → (j:ℝ) ≤ a - 15998)
    (hstep : ∀ j : ℕ, j₀ ≤ j → j < 48000 → cover j →
      cover (j+1) ∨
      a ≤ 3*a - 96000 - j + 12 ∨
      (a ≤ 2*(j:ℝ) + 3 ∧
        (a ≤ 7*a/3 - 13*48000/9 + 8 ∨
         a ≤ 24001 ∨ a ≤ 2*a - 56000 + 7))) :
    ¬cover j₀ := by
  intro init
  have reach : ∀ j : ℕ, j₀ ≤ j → j ≤ 48000 → cover j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => init
    | succ i hi ih =>
      intro htop
      have hc := ih (by omega)
      have hs := hcount i (by omega) hc
      have hlo : (j₀:ℝ) ≤ i := by exact_mod_cast hi
      rcases hstep i hi (by omega) hc with h | h | ⟨h, h'⟩
      · exact h
      · rcases hstart with ⟨_, he⟩ | he <;> rw [he] at hlo <;> push_cast at hlo <;> linarith
      · rcases h' with h' | h' | h' <;> linarith
  have h0 : j₀ ≤ 48000 := by omega
  have h := hcount 48000 le_rfl (reach 48000 h0 le_rfl)
  norm_num at h
  linarith

/-- Recovery of Z ≤ 48 from the clipped packing estimate of §2.
Here A = bB, r = sqrt q. -/
theorem recover {A G M m r e : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hr : 0 < r) (hm : 0 ≤ m) (hg : G ≤ 3*M) (hq : A = r^2*G)
    (he : e ≤ m/2) (hc : m ≤ 2*A/r + e) : m^2/(A*M) ≤ 48 := by
  have h₁ : m*r ≤ 4*A := by
    have h : m/2 ≤ 2*A/r := by linarith
    rw [le_div_iff₀ hr] at h
    linarith
  have h₂ : (m*r)^2 ≤ (4*A)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 4*A+m*r by positivity)]
  have h₃ : 0 < G := pos_of_mul_pos_right (hq ▸ hA : 0 < r^2*G) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < A*M)]
  apply le_of_mul_le_mul_right _ hA
  calc
    m^2*A = (m*r)^2*G := by rw [hq]; ring
    _ ≤ (4*A)^2*(3*M) := mul_le_mul h₂ hg h₃.le (by positivity)
    _ = 48*(A*M)*A := by ring

private theorem smaller {u : ℝ} {a b : ℕ} (hu : 1 < u) (h : a < b) :
    u^a/u^b < 1 := by
  have hp : 0 < u := by linarith
  exact (div_lt_one (pow_pos hp b)).mpr (pow_lt_pow_right₀ hu h)

private theorem rounding {u t z : ℝ} {i j k : ℕ} (hu : 1 < u) (ht : 0 < t)
    (htop : t ≤ u^j) (hz : |z| ≤ u^i / u^k) (h : i+j*2 < k) :
    |z| * t^2 < 1 := by
  have hp : 0 < u := by linarith
  calc
    |z| * t^2 ≤ (u^i/u^k)*(u^j)^2 :=
      mul_le_mul hz (pow_le_pow_left₀ ht.le htop 2) (by positivity) (by positivity)
    _ = u^(i+j*2) / u^k := by rw [pow_add, pow_mul, div_mul_eq_mul_div]
    _ < 1 := smaller hu h

/-- The strict rounding comparison after the cubic denominator bound.
Use b = u^48000 and square the denominator t in the written proof. -/
theorem roundBound {u t z : ℝ} (hu : 1 < u) (ht : 0 < t)
    (htop : t ≤ u^32900) (hz : |z| ≤ u^4100 / u^72000) :
    |z| * t^2 < 1 :=
  rounding (i := 4100) (j := 32900) (k := 72000) hu ht htop hz (by decide)

#print axioms coverMass
#print axioms noCover
#print axioms recover
#print axioms roundBound
end Lumen.Effective
