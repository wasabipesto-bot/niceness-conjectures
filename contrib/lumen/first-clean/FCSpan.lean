import FMRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

structure Span where
  lo : ℝ
  hi : ℝ

def digit (w : Span) := ⌊w.lo⌋₊

structure Fits (w : Span) : Prop where
  nonneg : 0 ≤ w.lo
  wide : w.lo + 1/2 < w.hi
  top : w.hi ≤ digit w + (1:ℝ)

theorem constant_digit {w : Span} (h : Fits w) (hx : x ∈ Set.Ico w.lo w.hi) :
    ⌊x⌋₊ = digit w :=
  (Nat.floor_eq_iff (h.nonneg.trans hx.1)).mpr
    ⟨(Nat.floor_le h.nonneg).trans hx.1,hx.2.trans_le h.top⟩

theorem ordered {s t : Span} (hs : Fits s) (ht : Fits t) (he : s.hi ≤ t.lo) :
    digit s < digit t := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  have hl : (digit s:ℝ) ≤ s.lo := Nat.floor_le hs.nonneg
  linarith only [hl,hs.wide,he,ht.wide,ht.top]

theorem gap {s t : Span} (hs : Fits s) (he : s.lo+1 ≤ t.lo) :
    digit s < digit t := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  have hl : (digit s:ℝ) ≤ s.lo := Nat.floor_le hs.nonneg
  have hu : t.lo < (digit t:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hl,hu,he]

theorem slow_width {Y F : ℝ → ℝ} (m : Model Y F a (16/b)) (hb : 10000 ≤ b)
    (hr : r ∈ unit) (hu : r + depth (F r) ≤ 1) :
    Y r + 1/2 < Y (r + depth (F r)) := by
  have hd : r + depth (F r) ∈ unit :=
    ⟨add_nonneg hr.1 (depth_mem m hr).1,hu⟩
  have hp : 0 < a := by linarith only [m.ref.1]
  have ha : a * depth a = 31/100*a + 3/10 := by
    unfold depth
    field_simp
    ring
  have he : 16/b ≤ 16/10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
  have hh := (abs_le.mp (variation m hr)).1
  have ht := mul_le_mul_of_nonneg_left hh hp.le
  have hε := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 16/b) m.ref.2
  linarith only [ha,he,ht,hε,m.ref.1,(abs_le.mp (m.affine _ hd)).1,
    (abs_le.mp (m.affine _ hr)).2]

end Lumen.FirstClean
end
