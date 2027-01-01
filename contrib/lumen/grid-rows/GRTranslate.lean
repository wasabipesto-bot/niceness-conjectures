import Product
import UTRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint Lumen.Full Lumen.Cube Lumen.NearVertex
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

def stride (b p s : ℕ) := (b-1)*p^(2*s)

theorem stride_pos (hb : 1 < b) (hp : 0 < p) (s : ℕ) : 0 < stride b p s :=
  Nat.mul_pos (by omega) (by positivity)

theorem opposite (hb : 1 < b) (y : ℕ) : ∃ r < b-1, r+y ≡ 0 [MOD b-1] := by
  have hl : y ≤ (b-1)*y := Nat.le_mul_of_pos_left y (by omega)
  refine ⟨((b-1)*y-y) % (b-1),Nat.mod_lt _ (by omega),?_⟩
  apply ((Nat.mod_modEq _ _).add_right y).trans
  rw [Nat.sub_add_cancel hl]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

/-- Simultaneously enforce the whole translate and the digit-sum residue. -/
theorem origin (hb : 1 < b) (hp : 0 < p) (hd : p ∣ b)
    (hh : h < p^s) (r : ℕ) :
    ∃ a < stride b p s, ∀ n : ℕ,
      (∃ m : ℕ, a + stride b p s*n = p^s*h + p^(2*s)*m) ∧
      a + stride b p s*n ≡ r [MOD b-1] := by
  have hc : b.Coprime (b-1) := by
    have ht := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (b-1))
    rwa [Nat.sub_add_cancel hb.le] at ht
  have hu := (Nat.Coprime.of_dvd_left hd hc).symm.pow_right (2*s)
  let a := Nat.chineseRemainder hu r (p^s*h)
  refine ⟨a.val,Nat.chineseRemainder_lt_mul hu _ _ (by omega) (by positivity),?_⟩
  intro n
  have he : a.val + stride b p s*n ≡ a.val [MOD stride b p s] := by
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) |>.symm
  have ht := ((he.of_dvd (dvd_mul_left _ _)).trans a.property.2).symm
  have hl : p^s*h < p^(2*s) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_left hh (by positivity)
  have hx := ht.le_of_lt_add (by omega)
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hx).mp ht
  exact ⟨⟨m,by rw [← hm,Nat.add_sub_of_le hx]⟩,
    (he.of_dvd (dvd_mul_right _ _)).trans a.property.1⟩

end Lumen.GridRows
end
