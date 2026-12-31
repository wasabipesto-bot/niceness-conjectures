import BSMode

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Strips
open Finset Real Lumen.NearVertex Lumen.ShellEnergy Lumen.Saving Lumen.PolyTest
open Lumen.KL (wave unit_wave)
open Lumen.Fejer (Near hits moment)
open scoped BigOperators Classical
variable {s : Finset ℤ} {z : ℤ → ℝ × ℝ} {B L H i d b : ℕ} {N ξ ε δ Y c γ : ℝ}

def axis (v : Bool) (x : ℝ × ℝ) : ℝ := if v then x.2 else x.1

def harmonic (v : Bool) (n : ℕ) : ℤ × ℤ := if v then (0,n) else (n,0)

theorem harmonic_mem {n : ℕ} (v : Bool) (hp : 0 < n) (hn : n ≤ L) :
    harmonic v n ∈ box (L+1) ∧ harmonic v n ≠ (0,0) := by
  cases v <;> simp [mem_box,height,harmonic] <;> omega

theorem moment_le (hm : modes s z L ε) (v : Bool) (hb : 0 < B)
    {h : ℕ} (hp : 0 < h) (hl : h*B ≤ L) :
    ‖moment s (fun j => B * axis v (z j)) h‖ ≤ #s * ε := by
  obtain ⟨hk,hn⟩ := harmonic_mem v (Nat.mul_pos hp hb) hl
  have he (j : ℤ) : wave (h * ((B:ℝ) * axis v (z j))) =
      character (harmonic v (h*B)) (z j) := by
    cases v <;> simp [harmonic,axis,character,mul_assoc]
  simp_rw [moment,he]
  exact hm _ hk hn

theorem sum_le (hm : modes s z L ε) (v : Bool) (hb : 0 < B)
    (he : 0 ≤ ε) (hl : (H-1)*B ≤ L) :
    ∑ h ∈ Ico 1 H, ‖moment s (fun j => B * axis v (z j)) h‖ ≤
      H * ((#s:ℝ)*ε) := by
  calc
    _ ≤ ∑ _h ∈ Ico 1 H, (#s:ℝ)*ε := by
      refine sum_le_sum fun h hh => ?_
      obtain ⟨hp,hu⟩ := mem_Ico.mp hh
      exact moment_le hm v hb hp ((Nat.mul_le_mul_right _ (by omega : h ≤ H-1)).trans hl)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem simplify_bound {S : ℝ} (hs : 0 ≤ S) (hp : 0 < H)
    (hy : 0 < Y) (hh : Y ≤ 16*H) (he : ε ≤ 1/Y) :
    π^2 / (4*H) * (S + 2 * (H * (S*ε))) ≤ (9/2)*π^2 * S / Y := by
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr hp
  calc
    _ = π^2*S/4 * (1/(H:ℝ) + 2*ε) := by field_simp
    _ ≤ π^2*S/4 * (16/Y + 2*(1/Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine add_le_add ((div_le_div_iff₀ hH hy).mpr ?_) (by gcongr)
      simpa only [one_mul] using hh
    _ = _ := by ring

theorem counted (hm : modes s z L ε) (v : Bool) (hb : 0 < B) (hp : 0 < H)
    (hl : (H-1)*B ≤ L) (he : 0 ≤ ε) (he' : ε ≤ 1/Y) (hy : 0 < Y)
    (hh : Y ≤ 16*H) (hr : (B:ℝ)*δ ≤ 1/(2*H)) :
    (#(hits s (fun j => B * axis v (z j)) (B*δ)):ℝ) ≤ (9/2)*π^2 * #s / Y := by
  refine (Fejer.count hp hr s _).trans (le_trans ?_
    (simplify_bound (Nat.cast_nonneg _) hp hy hh he'))
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le hm v hb he hl) (by norm_num)))
    (by positivity)

end Lumen.Strips
end
