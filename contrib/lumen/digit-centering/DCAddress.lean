import PCScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

def address (P : ℕ) (z : ℝ × ℝ) : Idx :=
  (⌊(P:ℝ)*z.1⌋.toNat,⌊(P:ℝ)*z.2⌋.toNat)

theorem address_mem (hp : 0 < P) {z : ℝ × ℝ} (hz : InSquare z) :
    address P z ∈ nodes P := by
  have aux (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : ⌊(P:ℝ)*x⌋.toNat < P := by
    have he : ⌊(P:ℝ)*x⌋ < (P:ℤ) := by
      rw [Int.floor_lt,Int.cast_natCast]
      exact mul_lt_of_lt_one_right (by positivity) hx.2
    omega
  exact mem_product.mpr ⟨mem_range.mpr (aux _ hz.1),mem_range.mpr (aux _ hz.2)⟩

theorem coarsen (P : ℕ) (hb : 0 < b) {x y : ℝ}
    (h : ⌊((P*b:ℕ):ℝ)*x⌋ = ⌊((P*b:ℕ):ℝ)*y⌋) : ⌊(P:ℝ)*x⌋ = ⌊(P:ℝ)*y⌋ := by
  have e (t : ℝ) : ⌊((P*b:ℕ):ℝ)*t⌋ / (b:ℤ) = ⌊(P:ℝ)*t⌋ := by
    rw [← Int.floor_div_natCast,Nat.cast_mul,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  rw [← e,← e y,h]

theorem combine_mem (hu : u ∈ nodes P) (hj : j ∈ nodes r) :
    combine r u j ∈ nodes (P*r) := by
  have aux {a x : ℕ} (ha : a < P) (hx : x < r) : x + r*a < P*r := by
    have h := Nat.mul_le_mul_right r ha
    rw [Nat.succ_mul,mul_comm a] at h
    omega
  simp only [nodes,mem_product,mem_range,combine] at *
  exact ⟨aux hu.1 hj.1,aux hu.2 hj.2⟩

theorem floor_at (hp : 0 < P) (hr : 0 < r) (v : ℕ) {i : ℕ} (hi : i < r) :
    ⌊(P:ℝ)*((↑(i+r*v):ℝ)/↑(P*r))⌋ = (v:ℤ) := by
  have hh : (i:ℝ) < r := by exact_mod_cast hi
  push_cast
  rw [Int.floor_eq_iff,Int.cast_natCast]
  constructor <;> field_simp <;> nlinarith

theorem address_at (hp : 0 < P) (hr : 0 < r) (u : Idx) (hj : j ∈ nodes r) :
    address P (point (P*r) (combine r u j)) = u := by
  simp only [nodes,mem_product,mem_range] at hj
  simp only [address,point,combine,floor_at hp hr _ hj.1,floor_at hp hr _ hj.2,
    Int.toNat_natCast,Prod.mk.eta]

end Lumen.DigitCenter
end
