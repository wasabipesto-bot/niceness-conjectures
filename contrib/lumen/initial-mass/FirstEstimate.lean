import MassRange

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}
open Lumen.Tail (total)
open Lumen.Initial (firstDepth)
open Real (exp log)
variable {s n a : ℕ}

def inverse (p R i : ℕ) [NeZero p] : ℕ :=
  ((↑(R^i) : ZMod (p^i))⁻¹).val

omit [NeZero R] in
theorem compatible (hc : p.Coprime R) (i : ℕ) :
    R^i*inverse p R i ≡ 1 [MOD p^i] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one,inverse,ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one _ ((hc.symm.pow_left i).pow_right i)

theorem exp_upper {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    exp x ≤ 1 + exp 1 * x := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos x).ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h') h]

theorem first_estimate (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 160 ≤ log p) (hi : 1 ≤ i) (hd : i ≤ firstDepth p) :
    1 - 3*(i:ℝ)^2/p ≤ total p R v 2 i ∧
    total p R v 2 i ≤ 1 + exp 1 * (8*(i:ℝ)^2/p) := by
  have he : Initial.Short p i :=
    le_trans (Nat.cast_le.mpr hd) (Initial.first p).2
  obtain ⟨hs,ht⟩ := Initial.scale hl he
  obtain ⟨h₁,h₂⟩ := early hp h hc hv hi hs
  refine ⟨?_, h₂.trans (exp_upper (by positivity) ht)⟩
  linarith only [h₁,room (p:=p) (le_refl i),show 0 ≤ 1/(4*(p:ℝ)) by positivity]

end Lumen.Start
end
