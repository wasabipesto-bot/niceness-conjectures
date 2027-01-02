import FCSpan

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

def offset (q b x : ℝ) :=
  if h : Long (graph q b x) (speed q b x) then Classical.choose h else 0

def portion (q b x : ℝ) : Span :=
  let r := offset q b x
  ⟨x+r,x+(r+depth (speed q b x r))⟩

def rise (q b : ℝ) (w : Span) : Span := ⟨height q b w.lo,height q b w.hi⟩

structure Inside (q b x : ℝ) (w : Span) : Prop where
  fast : Fits w
  slow : Fits (rise q b w)
  left : x ≤ w.lo
  right : w.hi ≤ x+1
  boundary : w.lo = x ∨ height q b w.lo = (⌊height q b w.lo⌋:ℝ)
  size : w.hi = w.lo + depth (Lumen.CurvedUnits.slope q (w.lo/b))

theorem at_start (c : Cell q b x) (hb : 10000 ≤ b) (hn : x = (n:ℝ))
    (hr : r ∈ unit) (hd : r = 0 ∨ graph q b x r = (⌊graph q b x r⌋:ℝ))
    (hu : r + depth (speed q b x r) ≤ 1)
    (hf : ∀ t ∈ Set.Ico r (r+depth (speed q b x r)), ⌊graph q b x t⌋ = ⌊graph q b x r⌋) :
    Inside q b x ⟨x+r,x+(r+depth (speed q b x r))⟩ := by
  let Y := graph q b x
  let F := speed q b x
  change r + depth (F r) ≤ 1 at hu
  have m := model c
  have hw : 61/100 ≤ depth (F r) := (width (m.slopes _ hr)).1
  have hx : 0 ≤ x := by rw [hn]; positivity
  have hp := c.base
  have hy : 0 ≤ Y r := by
    unfold Y graph height
    exact mul_nonneg hp.le (Real.rpow_nonneg
      (div_nonneg (add_nonneg hx hr.1) hp.le) _)
  have ht : Y (r+depth (F r)) ≤ (⌊Y r⌋₊:ℝ)+1 := by
    have hh := (floors m hr (lt_add_of_pos_right r (lt_of_lt_of_le (by norm_num) hw)) hu).mp hf
    change Y (r+depth (F r)) ≤ (⌊Y r⌋:ℝ)+1 at hh
    rw [← Int.natCast_floor_eq_floor hy,Int.cast_natCast] at hh
    exact hh
  have hl : 0 ≤ x+r := add_nonneg hx hr.1
  have he : ⌊x+r⌋₊ = n := (Nat.floor_eq_iff hl).mpr
    ⟨by linarith only [hr.1,hn],by linarith only [hn,hu,hw]⟩
  change Inside q b x ⟨x+r,x+(r+depth (F r))⟩
  have hh : Y r + 1/2 < Y (r+depth (F r)) := slow_width m hb hr hu
  have hr' : x+(r+depth (F r)) ≤ x+1 := add_le_add le_rfl hu
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨hl,?_,?_⟩
    · change x+r+1/2 < x+(r+depth (F r))
      linarith only [hw]
    · change x+(r+depth (F r)) ≤ (⌊x+r⌋₊:ℝ)+1
      rw [he,← hn]
      exact hr'
  · change Fits ⟨Y r,Y (r+depth (F r))⟩
    exact ⟨hy,hh,ht⟩
  · change x ≤ x+r
    exact le_add_of_nonneg_right hr.1
  · exact hr'
  · change x+r = x ∨ Y r = (⌊Y r⌋:ℝ)
    exact hd.imp (fun e => by rw [e,add_zero]) id
  · change x+(r+depth (F r)) = x+r+depth (F r)
    exact (add_assoc _ _ _).symm

theorem contained (c : Cell q b x) (hb : 10000 ≤ b) (hn : x = (n:ℝ))
    (h : Long (graph q b x) (speed q b x)) : Inside q b x (portion q b x) := by
  unfold portion offset
  rw [dite_eq_left h]
  obtain ⟨hr,hd,hu,hf⟩ := Classical.choose_spec h
  exact at_start c hb hn hr hd hu hf

end Lumen.FirstClean
end
