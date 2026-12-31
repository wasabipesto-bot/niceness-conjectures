import BSCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Strips
open Finset Real Lumen.NearVertex Lumen.ShellEnergy Lumen.Saving Lumen.PolyTest
open Lumen.KL (wave unit_wave)
open Lumen.Fejer (Near hits moment)
open scoped BigOperators Classical
variable {s : Finset ℤ} {z : ℤ → ℝ × ℝ} {B L H i d b : ℕ} {N ξ ε δ Y c γ : ℝ}

def closeTo (B : ℕ) (δ x : ℝ) := ∃ a : ℤ, |x - (a:ℝ)/B| ≤ δ

def boundary (s : Finset ℤ) (z : ℤ → ℝ × ℝ) (B : ℕ) (δ : ℝ) :=
  s.filter fun j => closeTo B δ (z j).1 ∨ closeTo B δ (z j).2

theorem rescale {x : ℝ} (hb : 0 < B) (hx : closeTo B δ x) :
    Near (B*δ) (B*x) := by
  obtain ⟨a,ha⟩ := hx
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  refine ⟨a,?_⟩
  rw [show (B:ℝ)*x-a = B*(x-(a:ℝ)/B) by field_simp,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ha hp.le

theorem both (hm : modes s z L ε) (hb : 0 < B) (hp : 0 < H)
    (hl : (H-1)*B ≤ L) (he : 0 ≤ ε) (he' : ε ≤ 1/Y) (hy : 0 < Y)
    (hh : Y ≤ 16*H) (hr : (B:ℝ)*δ ≤ 1/(2*H)) :
    (#(boundary s z B δ):ℝ) ≤ 9*π^2 * #s / Y := by
  let t (v : Bool) := hits s (fun j => B * axis v (z j)) (B*δ)
  have hsub : boundary s z B δ ⊆ t false ∪ t true := by
    intro j hj
    obtain ⟨hs,h⟩ := mem_filter.mp hj
    rcases h with hx|hx
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hs,rescale hb hx⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hs,rescale hb hx⟩))
  have h (v : Bool) : (#(t v):ℝ) ≤ (9/2)*π^2 * #s / Y :=
    counted hm v hb hp hl he he' hy hh hr
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have hu' : (#(boundary s z B δ):ℝ) ≤ #(t false) + (#(t true):ℝ) := by exact_mod_cast hu
  exact hu'.trans ((add_le_add (h false) (h true)).trans_eq (by ring))

theorem length_bounds (hy : 16 ≤ Y) :
    0 < ⌊Y/8⌋₊ ∧ Y ≤ 16*⌊Y/8⌋₊ ∧ 8*(⌊Y/8⌋₊:ℝ) ≤ Y := by
  have h1 := Nat.lt_floor_add_one (Y/8)
  have h2 := Nat.floor_le (show 0 ≤ Y/8 by linarith)
  have hp : 0 < (⌊Y/8⌋₊:ℝ) := by linarith
  exact ⟨Nat.cast_pos.mp hp, by linarith, by linarith⟩

theorem strips (hm : modes s z L ε) (hb : 0 < B)
    (hy : 16 ≤ Y) (hl : B*Y ≤ (L:ℝ)) (hr : (B:ℝ)*δ ≤ 4/Y)
    (he : 0 ≤ ε) (he' : ε ≤ 1/Y) :
    (#(boundary s z B δ):ℝ) ≤ 9*π^2 * #s / Y := by
  obtain ⟨hp,hh,hu⟩ := length_bounds hy
  have hy' : 0 < Y := by linarith
  refine both hm hb hp ?_ he he' hy' hh (hr.trans ?_)
  · have h : (B:ℝ)*⌊Y/8⌋₊ ≤ L := (mul_le_mul_of_nonneg_left
      (show (⌊Y/8⌋₊:ℝ) ≤ Y by linarith) (Nat.cast_nonneg B)).trans hl
    rw [mul_comm]
    exact (Nat.mul_le_mul_left B (Nat.sub_le _ _)).trans (by exact_mod_cast h)
  · exact (div_le_div_iff₀ hy' (by positivity)).mpr (by linarith)

end Lumen.Strips
end
