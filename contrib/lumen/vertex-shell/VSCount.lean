import VSFourier
import VSSmall

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

variable {s : Finset ℤ} {S : Finset (ℤ × ℤ)}

theorem per_vertex (hK : 0 < K) (hR : 1 ≤ R) (he : R^3 = K)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : ∀ u ∈ s, Resonant K R β u v) :
    (#s:ℝ) ≤ 105*π^2 * R^2 := by
  have hc : 100*R^2 ≤ 105*π^2 * R^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
    linarith only [pow_le_pow_left₀ (by norm_num) Real.two_le_pi 2]
  rcases le_total 20 R with hr | hr
  · rcases le_total β (1/R) with h | h
    · refine (small_beta hK hR he hb h hs).trans (le_trans ?_ hc)
      linarith only [sq_nonneg R]
    · exact fourier_bound hK hr he h hb' hs
  · have ht : s ⊆ Icc (-((2*K:ℕ):ℤ)) ((2*K:ℕ):ℤ) :=
      fun u hu => mem_Icc.mpr (abs_le.mp (bounds (hs u hu)).1)
    refine (Nat.cast_le.mpr (card_le_card ht)).trans ((box_bound K hK).trans (le_trans ?_ hc))
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]

theorem row_bound (hK : 0 < K) (hR : 1 ≤ R) (he : R^3 = K)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : ∀ p ∈ S, Resonant K R β p.1 p.2) (z : ℤ) :
    (#(S.filter fun p => p.2 = z):ℝ) ≤ 105*π^2 * R^2 := by
  let t := S.filter fun p => p.2 = z
  have hi : Set.InjOn Prod.fst (↑t : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    exact Prod.ext hpq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [← card_image_of_injOn hi]
  apply per_vertex (v:=z) hK hR he hb hb'
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  rw [← h2]
  exact hs p h1

/-- Any finite subset of the shell. R³ = K, so R⁵ = K^(5/3). -/
theorem shell_bound (hK : 0 < K) (hR : 1 ≤ R) (he : R^3 = K)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : ∀ p ∈ S, Resonant K R β p.1 p.2) :
    (#S:ℝ) ≤ 525*π^2 * R^5 := by
  let t := Icc (-((2*K:ℕ):ℤ)) ((2*K:ℕ):ℤ)
  have hc : ∀ p ∈ S, ∃ z ∈ t, p.2 = z := by
    intro p hp
    exact ⟨p.2,mem_Icc.mpr (abs_le.mp (bounds (hs p hp)).2),rfl⟩
  refine (cover (s:=S) (t:=t) (B:=105*π^2 * R^2) (fun z p => p.2 = z) hc
    (fun z _ => row_bound hK hR he hb hb' hs z)).trans ?_
  refine (mul_le_mul_of_nonneg_right (box_bound K hK) (by positivity)).trans ?_
  rw [← he]
  exact le_of_eq (by ring)

def pairs (K : ℕ) (R β : ℝ) :=
  let t := Icc (-((2*K:ℕ):ℤ)) ((2*K:ℕ):ℤ)
  (t ×ˢ t).filter fun p => Resonant K R β p.1 p.2

theorem mem_pairs (p : ℤ × ℤ) :
    p ∈ pairs K R β ↔ Resonant K R β p.1 p.2 := by
  refine ⟨fun hp => (mem_filter.mp hp).2,fun hp => mem_filter.mpr ⟨?_,hp⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (bounds hp).1),
    mem_Icc.mpr (abs_le.mp (bounds hp).2)⟩

theorem count_pairs (hK : 0 < K) (hR : 1 ≤ R) (he : R^3 = K)
    (hb : 0 < β) (hb' : β ≤ 1) :
    (#(pairs K R β):ℝ) ≤ 525*π^2 * R^5 :=
  shell_bound hK hR he hb hb' (fun p hp => (mem_pairs p).mp hp)

end Lumen.Shell
end
