import FMSum
import FMBand
import FMRound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

def weight (q u v : ℝ) := 2/5*(v-u)+19/50*(v^q-u^q)
def mass (q b u v : ℝ) := total q b (start b u) (units b u v)

theorem full_piece (h : Band q u v) (hp : 0 < b) (r : Inward b u v A n) :
    Piece q b A n := by
  refine ⟨h.exponent,?_,?_,?_⟩
  · linarith only [r.low,mul_le_mul_of_nonneg_left h.lo hp.le]
  · linarith only [r.high,mul_le_mul_of_nonneg_left h.hi hp.le]
  intro t ht
  apply band_slope h
  rw [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm u b,mul_comm v b]
  exact ⟨r.low.trans ht.1,ht.2.trans r.high⟩

theorem height_at (q x : ℝ) (hp : 0 < b) :
    height q b (b*x) = b*x^q := by
  rw [height,mul_div_cancel_left₀ _ hp.ne']

theorem ends (h : Band q u v) (hp : 0 < b) (r : Inward b u v A n) :
    b*weight q u v - 2 ≤ 2/5*(n:ℝ) + 19/50*(height q b (A+n)-height q b A) := by
  have h0 : A ≤ A+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hl := slow h hp le_rfl (h0.trans r.high) r.low
  have hr := slow h hp (r.low.trans h0) le_rfl r.high
  rw [height_at _ _ hp] at hl hr
  unfold weight
  linarith only [hl,hr,r.low_gap,r.high_gap]

theorem lower (h : Band q u v) (h20 : 20 ≤ b)
    (hk : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    b*weight q u v - (50*b/K+73) ≤ mass q b u v := by
  have hp : 0 < b := by linarith
  have hr := rounded h h20
  unfold mass
  refine le_trans ?_ (piece_lower (full_piece h hp hr) hk hb)
  linarith only [ends h hp hr]

end Lumen.FirstMass
end
