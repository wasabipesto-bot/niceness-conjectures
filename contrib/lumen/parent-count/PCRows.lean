import PCLevel

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}
variable {X Y : Finset Node} {x y : Node}

structure Budget (T b B j : ℕ) (D : Finset ℕ) : Prop where
  param : 60000 ≤ T
  growth : (32*T^4)^5 ≤ b
  scale : b ≤ B
  mask : (#D:ℝ) ≤ 3/10*b
  history : 1000*(1000+4*j) ≤ b

theorem exceptions (hq : power q) (h : Budget T b B j D) :
    ∃ E F : Finset ℕ, 2*(T:ℝ)^2*((#E:ℝ)+#F) ≤ B ∧
      ∀ x : Node, Live q B j x → x.P ∉ E → x.Q ∉ F → Ready q B b D x := by
  have he : ∃ p, power p ∧ q*p = 1 := by
    rcases hq with rfl|rfl
    · exact ⟨2/3,Or.inr rfl,by norm_num⟩
    exact ⟨3/2,Or.inl rfl,by norm_num⟩
  obtain ⟨p,hp,hrec⟩ := he
  have hb : 100000 ≤ b := by have := h.history; omega
  have hB := hb.trans h.scale
  have hr (z : ℝ) (hz : power z) : Row z (originRow B) B b :=
    ⟨hz,by omega,by exact_mod_cast h.scale,(row_bounds (by omega)).1,(row_bounds (by omega)).2⟩
  have hlen : (originRow B:ℝ) + (↑(B-originRow B):ℝ) ≤ B := by
    have ho : originRow B + (B-originRow B) ≤ B := by unfold originRow; omega
    exact_mod_cast ho
  obtain ⟨E,_,F,_,hc,hl⟩ := branching D hrec (hr q hq) hlen (hr p hp) hlen
    h.param h.growth h.mask
  refine ⟨E.image (originRow B + ·), F.image (originRow B + ·),?_,?_⟩
  · refine le_trans ?_ hc
    exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr card_image_le)
      (Nat.cast_le.mpr card_image_le)) (by positivity)
  intro x hx hx₁ hx₂
  obtain ⟨hP,hj⟩ := row_offset (B:=B) hx.guard.fast
  obtain ⟨hQ,hk⟩ := row_offset (B:=B) hx.guard.slow
  have m := hl _ hj (fun h' => hx₁ (mem_image.mpr ⟨_,h',hP⟩))
    _ hk (fun h' => hx₂ (mem_image.mpr ⟨_,h',hQ⟩))
  rw [hP,hQ] at m
  have hg := gap1000 hx.guard (by exact_mod_cast hB) hx.shape
  have hk' : (↑(1000:ℕ):ℝ)*(localSlope q B x.w+16/B) ≤ (↑(1000:ℕ):ℝ)-1 := by
    push_cast
    exact hg
  have hh : 1000*(1000+2*#x.H) ≤ b := by rw [hx.size]; have := h.history; omega
  obtain ⟨ha,hd⟩ := m x.w hx.shape 1000 (by decide) hk' x.H hh
  exact ⟨le_trans (by linarith only) ha,hd⟩

end Lumen.ParentCount
end
