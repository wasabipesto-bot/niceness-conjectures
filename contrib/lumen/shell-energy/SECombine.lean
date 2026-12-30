import SEShell

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ShellEnergy
open Finset Real Lumen.Intervals Lumen.NearVertex
open scoped BigOperators Classical
variable {K m : ℕ} {D Q R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

def mass (m : ℕ) (R N ξ w : ℝ) (S : Finset (ℤ × ℤ)) :=
  ∑ i ∈ range m, weight ξ N w i *
    ∑ p ∈ S, ‖average R N ξ (start w i) w p.1 p.2‖^2

theorem by_frequency :
    mass m R N ξ w S = ∑ p ∈ S, ∑ i ∈ range m, energy R N ξ w p.1 p.2 i := by
  unfold mass energy
  simp_rw [mul_sum]
  rw [sum_comm]

theorem separate {α : Type*} {s : Finset α} {f : α → ℝ}
    (a : α → Prop) [DecidablePred a] {B U V : ℝ}
    (hu : ∀ x ∈ s, ¬a x → f x ≤ B+U) (hv : ∀ x ∈ s, a x → f x ≤ B+V) :
    ∑ x ∈ s, f x ≤ (#s:ℝ)*B + (#(s.filter fun x => ¬a x):ℝ)*U + (#(s.filter a):ℝ)*V := by
  have h1 := sum_le_card_nsmul (s.filter a) f (B+V) (fun x hx =>
    hv x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have h2 := sum_le_card_nsmul (s.filter fun x => ¬a x) f (B+U) (fun x hx =>
    hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have ht := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not,nsmul_eq_mul,nsmul_eq_mul] at ht
  refine ht.trans_eq ?_
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=s) a)
  rw [Nat.cast_add] at hc
  rw [← hc]
  ring

structure Data (m K : ℕ) (R N w D Q : ℝ) : Prop where
  scales : Scales m R N w K
  beta : R/N ≤ 1
  cubeK : D^3 = K
  cubeR : Q^3 = R
  off : 24*(R/N)*K*w^2 ≤ min (R/N) (1/D)
  cubic : 96*(R/N)*K*w^2 ≤ 1

theorem Data.posK (s : Data m K R N w D Q) : 0 < K := by
  exact_mod_cast s.scales.hk

theorem Data.oneD (s : Data m K R N w D Q) : 1 ≤ D := by
  have h : (1:ℝ) ≤ K := by exact_mod_cast s.posK
  by_contra! hd
  have h1 : 0 < D := by
    by_contra! h'
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) h'
    linarith only [h2,s.cubeK,h]
  linarith only [pow_lt_pow_left₀ hd h1.le (by decide : 3 ≠ 0),s.cubeK,h]

theorem Data.posQ (s : Data m K R N w D Q) : 0 < Q := by
  by_contra! h
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Q) h,s.cubeR,s.scales.hr]

theorem Data.radius (s : Data m K R N w D Q) :
    R*K*(1/(Q*D))^3 = 1 := by
  have h1 := s.posQ
  have h2 : 0 < D := by linarith only [s.oneD]
  rw [← s.cubeK,← s.cubeR]
  field_simp

theorem split_bound (s : Data m K R N w D Q) (hs : S ⊆ band K) (ξ : ℝ) :
    mass m R N ξ w S ≤
      (#S:ℝ)*baseCost m R w K +
      (#(S.filter fun p => ¬exceptional D (R/N) p):ℝ)*(36*w*(4*D/(R*w))^2) +
      (#(S.filter (exceptional D (R/N))):ℝ)*(36*w*(57*(1/(Q*D))/w)^2) := by
  rw [by_frequency]
  apply separate (exceptional D (R/N))
  · intro p hp ho
    exact mode_off s.scales (shell_cast.mp (hs hp)) s.beta s.oneD rfl s.off ho ξ
  · intro p hp _
    have h1 := s.posQ
    have h2 : 0 < D := by linarith only [s.oneD]
    exact mode_cubic s.scales (shell_cast.mp (hs hp)) (by positivity) s.radius s.cubic ξ

end Lumen.ShellEnergy
end
