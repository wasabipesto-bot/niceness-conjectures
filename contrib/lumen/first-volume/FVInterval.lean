import FVEnds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

theorem points (hb : 10000 ≤ B) (hi : e ∈ pool B) :
    Point B (sq B e).lo (cb B e).lo ∧ Point B (sq B e).hi (cb B e).hi := by
  have hp : 0 < B := by linarith
  have h := good hb hi
  have hw := h.square.wide
  cases e with
  | inl i =>
    have l := bounds squares hb (inl_mem_disjSum.mp hi)
    change (block (3/2) B ((1/2)^2) i).lo+1/2 < (block (3/2) B ((1/2)^2) i).hi at hw
    have hh : (block (3/2) B ((1/2)^2) i).hi ≤ B*(199/200)^2 :=
      by linarith only [l.high,hp]
    have le : (block (3/2) B ((1/2)^2) i).lo ≤ (block (3/2) B ((1/2)^2) i).hi := by linarith only [hw]
    exact ⟨from_square hp l.low (le.trans hh),from_square hp (l.low.trans le) hh⟩
  | inr i =>
    have r := bounds cubes hb (inr_mem_disjSum.mp hi)
    have ll := r.low'
    have hh := r.high'
    rw [cube_square (by norm_num)] at ll hh
    change (other (2/3) B ((2/3)^3) i).lo+1/2 < (other (2/3) B ((2/3)^3) i).hi at hw
    have hl : B*(1/2)^2 ≤ (other (2/3) B ((2/3)^3) i).lo :=
      by linarith only [ll,hp]
    have h1 := r.inner.fast.nonneg
    have h2 : 0 ≤ (block (2/3) B ((2/3)^3) i).hi :=
      by linarith only [h1,r.inner.fast.wide]
    have h3 := le_trans (by linarith only [hw] :
      (other (2/3) B ((2/3)^3) i).lo ≤ (other (2/3) B ((2/3)^3) i).hi) hh
    have h4 : B*(1/2)^2 ≤ (other (2/3) B ((2/3)^3) i).hi := by linarith only [hl,hw]
    exact ⟨from_cube hp h1 hl h3,from_cube hp h2 h4 hh⟩

def interval (B : ℝ) (e : ℕ ⊕ ℕ) :=
  Set.Ico (root B (sq B e).lo) (root B (sq B e).hi)

theorem trace_pair (hb : 10000 ≤ B) (hi : e ∈ pool B) (ht : t ∈ interval B e) :
    t ∈ Set.Ico (1/2:ℝ) (199/200) ∧
    B*t^2 ∈ Set.Ico (sq B e).lo (sq B e).hi ∧
    B*t^3 ∈ Set.Ico (cb B e).lo (cb B e).hi := by
  have hp : 0 < B := by linarith
  obtain ⟨l,r⟩ := points hb hi
  have hl : 0 ≤ root B (sq B e).lo := sqrt_nonneg _
  have hn := hl.trans ht.1
  refine ⟨⟨l.low.trans ht.1,ht.2.trans_le r.high⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact l.square.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ht.1 2) hp.le)
  · exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht.2 hn (by decide : 2 ≠ 0)) hp).trans_eq r.square
  · exact l.cube.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ht.1 3) hp.le)
  · exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht.2 hn (by decide : 3 ≠ 0)) hp).trans_eq r.cube

end Lumen.FirstVolume
end
