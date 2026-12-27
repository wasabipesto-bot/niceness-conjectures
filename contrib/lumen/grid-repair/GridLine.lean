import LumenWindows
import Mathlib.Data.Nat.GCD.Basic

/- Contributor: Lumen, model GPT-6
   Issue 189. The linear near-integer test puts large sets on one line. -/
namespace Lumen.Grid

def det (e : ℕ → ℤ) (x y : ℕ) : ℤ := x * e y - y * e x

private theorem detBound {b K M : ℕ} (hb : 0 < b) (hm : 0 < M)
    {A Q : ℤ} (hq : (M:ℤ)*Q = (b:ℤ)^3)
    (e : ℕ → ℤ) (x y : ℕ)
    (hx : M*x ≤ b^2) (hy : M*y ≤ b^2)
    (rx : (M:ℤ)*|A*x-Q*e x| ≤ (b:ℤ)*K)
    (ry : (M:ℤ)*|A*y-Q*e y| ≤ (b:ℤ)*K) :
    M*(det e x y).natAbs ≤ 2*K := by
  have he : (b:ℤ)^3*M*det e x y =
      (M:ℤ)*y*(M*(A*x-Q*e x)) - (M:ℤ)*x*(M*(A*y-Q*e y)) := by
    unfold det
    rw [← hq]
    ring
  have hx' : (M:ℤ)*x ≤ (b:ℤ)^2 := by exact_mod_cast hx
  have hy' : (M:ℤ)*y ≤ (b:ℤ)^2 := by exact_mod_cast hy
  have ht : (M:ℤ)*|det e x y| ≤ 2*(K:ℤ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (b:ℤ)^3 by positivity)
    rw [← mul_assoc, ← abs_of_nonneg (show 0 ≤ (b:ℤ)^3*M by positivity),
      ← abs_mul, he]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    linarith only [mul_le_mul hy' rx (by positivity) (by positivity),
      mul_le_mul hx' ry (by positivity) (by positivity)]
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

private theorem independent {S : Finset ℕ} {K M : ℕ} (hm : 0 < M)
    (e : ℕ → ℤ) (bound : ∀ x ∈ S, ∀ y ∈ S, M*(det e x y).natAbs ≤ 2*K)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : det e x y ≠ 0) :
    M ≤ 2*K ∧ S.card ≤ (4*K+1)^2 := by
  have bd (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      (det e i j).natAbs ≤ 2*K :=
    (Nat.le_mul_of_pos_left _ hm).trans (bound _ hi _ hj)
  have hM : M ≤ 2*K :=
    (Nat.le_mul_of_pos_right M (Int.natAbs_pos.mpr hxy)).trans (bound x hx y hy)
  let f := fun i j => (det e i j + 2*(K:ℤ)).toNat
  have hf (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : f i j < 4*K+1 := by
    have := bd i hi j hj
    dsimp [f]; omega
  have recover (i : ℕ) (hi : i ∈ S) (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S)
      (h : f i u = f i v) : det e i u = det e i v := by
    have h1 := bd i hi u hu
    have h2 := bd i hi v hv
    dsimp [f] at h; omega
  let P := Finset.range (4*K+1)
  refine ⟨hM, ?_⟩
  rw [show (4*K+1)^2 = (P ×ˢ P).card by simp [P, sq]]
  apply Finset.card_le_card_of_injOn (fun j => (f x j, f y j))
  · intro j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hf x hx j hj), Finset.mem_range.mpr (hf y hy j hj)⟩
  · intro u hu v hv eq
    have h1 := recover x hx u v hu hv (congrArg Prod.fst eq)
    have h2 := recover y hy u v hu hv (congrArg Prod.snd eq)
    suffices (u:ℤ) = (v:ℤ) by omega
    apply mul_left_cancel₀ hxy
    unfold det at *
    linear_combination (y:ℤ)*h1 - (x:ℤ)*h2

private theorem reduceLine {S : Finset ℕ} (R : ℕ → ℤ) {x : ℕ}
    (hx : 0 < x) (hr : R x ≠ 0)
    (h : ∀ z ∈ S, (x:ℤ)*R z = (z:ℤ)*R x) :
    ∃ v : ℕ, 0 < v ∧ ∀ z ∈ S, v ∣ z ∧ z/v ≤ (R z).natAbs := by
  obtain ⟨v, w, hc, hv, hw⟩ := Nat.exists_coprime x (R x).natAbs
  have hp : 0 < v := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hv; omega)
  have hw' : 0 < w := by
    have := Int.natAbs_pos.mpr hr
    by_contra! he
    rw [show w = 0 by omega, zero_mul] at hw
    omega
  refine ⟨v, hp, ?_⟩
  intro z hz
  have h1 := congrArg Int.natAbs (h z hz)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have he : v*(R z).natAbs = z*w := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (R x).natAbs hx)
    linarith only [h1, congrArg (fun a => a*(R z).natAbs) hv, congrArg (fun a => z*a) hw]
  have hd : v ∣ z := hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right v (R z).natAbs)
  refine ⟨hd, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_div_cancel' hd, he]
  exact Nat.le_mul_of_pos_right _ hw'

/-- If the error does not vanish, either two determinants encode S
in a small box, or S lies on a single short progression. -/
theorem gridLine {b K M : ℕ} (hb : 0 < b) (hm : 0 < M) (S : Finset ℕ)
    (hs : ∀ z ∈ S, M*z ≤ b^2)
    (A Q : ℤ) (hq : (M:ℤ)*Q = (b:ℤ)^3) (e : ℕ → ℤ)
    (hr : ∀ z ∈ S, (M:ℤ)*|A*z-Q*e z| ≤ (b:ℤ)*K)
    (hne : ∃ x ∈ S, 0 < x ∧ A*x-Q*e x ≠ 0) :
    (M ≤ 2*K ∧ S.card ≤ (4*K+1)^2) ∨
    ∃ v : ℕ, 0 < v ∧ ∀ z ∈ S, v ∣ z ∧ M*(z/v) ≤ b*K := by
  obtain ⟨x, hx, hp, hn⟩ := hne
  by_cases h : ∀ z ∈ S, det e x z = 0
  · right
    let R := fun z : ℕ => A*z-Q*e z
    have he (z : ℕ) (hz : z ∈ S) : (x:ℤ)*R z = (z:ℤ)*R x := by
      have := h z hz
      unfold det at this
      dsimp [R]
      linear_combination -Q*this
    obtain ⟨v, hv, hd⟩ := reduceLine R hp hn he
    refine ⟨v, hv, ?_⟩
    intro z hz
    obtain ⟨hdv, hu⟩ := hd z hz
    refine ⟨hdv, (Nat.mul_le_mul_left M hu).trans ?_⟩
    have h1 := hr z hz
    rw [← Int.natCast_natAbs] at h1
    exact_mod_cast h1
  · left
    push Not at h
    obtain ⟨y, hy, hxy⟩ := h
    exact independent hm e
      (fun u hu v hv => detBound hb hm hq e u v (hs u hu) (hs v hv) (hr u hu) (hr v hv))
      hx hy hxy

#print axioms gridLine
end Lumen.Grid
