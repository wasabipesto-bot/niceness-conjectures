import Letters

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators
open scoped Classical

variable {X Y C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {p n m : ℕ}

def score (p : ℕ) (avail : C → ℕ) (bin : D → C) (U : Finset D)
    (x : Fin n → D) (y : Fin m → D) : ℝ :=
  if ok U x ∧ ok U y ∧ apart x y then weights p avail bin x y else 0

theorem separate (hp : 0 < p) (avail : C → ℕ) (ha : ∀ c, p-1 ≤ avail c)
    (bin : D → C) (U : Finset D) :
    Sep (fun (x : Fin n → D) (y : Fin m → D) => score p avail bin U x y / 10^(n+m)) := by
  have h := ((allowed (n := n) (m := m) U).mul signs).mul (bins hp avail ha bin)
  convert h using 1
  funext x y
  rw [show (10:ℝ) = 2*5 by norm_num, mul_pow]
  by_cases hx : ok U x <;> by_cases hy : ok U y <;> by_cases hxy : apart x y <;>
    simp [score, hx, hy, hxy]
  ring

theorem transfer (hp : 0 < p) (avail : C → ℕ) (ha : ∀ c, p-1 ≤ avail c)
    (bin : D → C) (U : Finset D) (lower : X → Fin n → D) (upper : Y → Fin m → D)
    (T : (X → Y → ℝ) →ₗ[ℝ] ℂ) {E : ℕ} {ε : ℝ}
    (ht : ∀ (g : X → ℝ) (f : Y → ℝ), (∀ x, |g x| ≤ 1) → (∀ y, |f y| ≤ 1) →
      ‖T (fun x y => g x * f y)‖^E ≤ ε) :
    ‖T (fun x y => score p avail bin U (lower x) (upper y))‖^E ≤ (10^(n+m))^E * ε := by
  let K := fun x y => score p avail bin U (lower x) (upper y) / 10^(n+m)
  have h : Sep K := (separate hp avail ha bin U).pull lower upper
  have he : (fun x y => score p avail bin U (lower x) (upper y)) =
      (10^(n+m) : ℝ) • K := by
    funext x y
    simp only [K, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
  exact mul_le_mul_of_nonneg_left (h.transfer T ht) (by positivity)

variable {S J : Type} [Fintype S] [Fintype J]

/-- Compare the original pair (x,y) with (x,z) for a redraw z at the same sample. -/
def difference (x : S → X) (y : S → Y) (z : S → J → Y) : (X → Y → ℝ) →ₗ[ℝ] ℂ where
  toFun K := 𝔼 s, ((K (x s) (y s) : ℂ) - 𝔼 j, (K (x s) (z s j) : ℂ))
  map_add' K L := by
    simp only [Pi.add_apply, Complex.ofReal_add, expect_add_distrib]
    simp_rw [add_sub_add_comm, expect_add_distrib]
  map_smul' a K := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    simp_rw [← mul_expect, ← mul_sub, ← mul_expect]

def Tests (x : S → X) (y : S → Y) (z : S → J → Y) (E : ℕ) (ε : ℝ) : Prop :=
  ∀ (g : X → ℂ) (f : Y → ℂ), (∀ a, ‖g a‖ ≤ 1) → (∀ b, ‖f b‖ ≤ 1) →
    ‖𝔼 s, g (x s) * (f (y s) - 𝔼 j, f (z s j))‖^E ≤ ε

theorem weighted (hp : 0 < p) (avail : C → ℕ) (ha : ∀ c, p-1 ≤ avail c)
    (bin : D → C) (U : Finset D) (lower : X → Fin n → D) (upper : Y → Fin m → D)
    (x : S → X) (y : S → Y) (z : S → J → Y) {E : ℕ} {ε : ℝ} (ht : Tests x y z E ε) :
    ‖𝔼 s, ((score p avail bin U (lower (x s)) (upper (y s)) : ℂ) -
      𝔼 j, (score p avail bin U (lower (x s)) (upper (z s j)) : ℂ))‖^E ≤ (10^(n+m))^E * ε := by
  apply transfer hp avail ha bin U lower upper (difference x y z)
  intro g f hg hf
  have hh := ht (fun a => g a) (fun b => f b) (by simpa using hg) (by simpa using hf)
  change ‖𝔼 s, (((g (x s) * f (y s) : ℝ) : ℂ) -
    𝔼 j, ((g (x s) * f (z s j) : ℝ) : ℂ))‖^E ≤ ε
  simp only [Complex.ofReal_mul, ← mul_expect, ← mul_sub]
  exact hh

end Lumen.Bins
end
