import FIPartition

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Intervals
open Finset Real Lumen.KL Lumen.NearVertex
open scoped BigOperators Classical
variable {i j m : ℕ} {u v : ℤ} {R N ξ w K : ℝ}

structure Scales (m : ℕ) (R N w K : ℝ) : Prop where
  hr : 0 < R
  hn : 0 < N
  hw : 0 < w
  hk : 0 < K
  hm : (m:ℝ)*w = 1/4
  hnw : 2 ≤ N*w
  hp : R*K/N^2 ≤ 1/4
  hs : R/N*w*(16*K) ≤ 1

def Shell (K : ℝ) (u v : ℤ) :=
  K ≤ max |(u:ℝ)| |(v:ℝ)| ∧ max |(u:ℝ)| |(v:ℝ)| < 2*K

def Vertex (u v : ℤ) := v ≠ 0 ∧ 1/4 ≤ center u v ∧ center u v ≤ 1

theorem bend_upper {t : ℝ} (hk : Shell K u v) (ht : 1/2 ≤ t ∧ t < 3/4) :
    |bend u v t| ≤ 16*K := by
  obtain ⟨hu,hv⟩ := max_le_iff.mp hk.2.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<6),abs_of_nonneg (by linarith only [ht.1] : 0 ≤ t)]
  linarith only [hu,hv,mul_le_of_le_one_right (abs_nonneg (v:ℝ))
    (by linarith only [ht.2] : t ≤ 1)]

theorem bend_exterior {t : ℝ} (h : 0 < K) (hk : Shell K u v) (he : ¬Vertex u v)
    (ht : 1/2 ≤ t ∧ t < 3/4) : K/4 ≤ |bend u v t| := by
  by_cases hv : |(v:ℝ)| ≤ K/4
  · have hu : K ≤ |(u:ℝ)| := (le_max_iff.mp hk.1).resolve_right (by linarith only [h,hv])
    have ha := abs_sub (bend u v t) (6*(v:ℝ)*t)
    rw [show bend u v t - 6*v*t = 2*u by unfold bend; ring,
      abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<6),abs_of_nonneg (by linarith only [ht.1] : 0 ≤ t)] at ha
    linarith only [h,hv,hu,ha,mul_le_of_le_one_right (abs_nonneg (v:ℝ))
      (by linarith only [ht.2] : t ≤ 1)]
  have hv' : v ≠ 0 := by
    intro hz
    subst v
    simp only [Int.cast_zero,abs_zero] at hv
    exact hv (by positivity)
  have hd : 1/4 ≤ |t-center u v| := by
    by_contra! hlt
    exact he ⟨hv',by constructor <;>
      linarith only [ht.1,ht.2,(abs_lt.mp hlt).1,(abs_lt.mp hlt).2]⟩
  rw [bend_abs hv' u t]
  linarith only [h,mul_le_mul (not_le.mp hv).le hd (by norm_num) (abs_nonneg _)]

theorem interval_square {B : ℝ} (s : Scales m R N w K) (hk : Shell K u v)
    (hi : i ∈ range m) (hb : 0 < B) (hb' : B ≤ K)
    (hl : ∀ t ∈ Set.Ico (start w i) (start w i+w), B ≤ |bend u v t|) (ξ : ℝ) :
    ‖average R N ξ (start w i) w u v‖^2 ≤ 676/(w^2*R*B) := by
  have hr := s.hr
  have hn := s.hn
  have hw := s.hw
  have hsum : ‖∑ j ∈ window ξ N (start w i) w, term R N ξ u v j‖ ≤ 13*N/√(R*B) := by
    by_cases he : (window ξ N (start w i) w).Nonempty
    · obtain ⟨l,hl',r,hr',n,hspan,hgap,ht⟩ :=
        translate (window_consecutive _ _ _ _) he R N ξ u v
      have h1 := ((mem_window hn).mp hl').1
      have h2 := ((mem_window hn).mp hr').2
      have hsub : spanGrid l ξ N n ⊆ Set.Ico (start w i) (start w i+w) := by
        rw [hspan]
        exact fun t h => ⟨h1.trans h.1.le,h.2.trans h2⟩
      rw [ht]
      exact Lumen.Second.grid_sum hr hn hb (le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hr.le) (sq_nonneg _))
        s.hp) (by linarith only [hgap,h1,h2]) s.hs
        (fun t h => hl t (hsub h)) (fun _ h => bend_upper hk (interior hw s.hm hi (hsub h)))
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) (normalize hn hw s.hnw hsum) 2).trans ?_
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem exterior (s : Scales m R N w K) (hk : Shell K u v)
    (he : ¬Vertex u v) (ξ : ℝ) :
    ∑ i ∈ range m, energy R N ξ w u v i ≤ 2704/(w^2*R*K) := by
  have hr := s.hr
  have hw := s.hw
  have hp := s.hk
  calc
    _ ≤ ∑ i ∈ range m, weight ξ N w i * (2704/(w^2*R*K)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _)
      refine (interval_square s hk hi (by positivity : 0 < K/4)
        (by linarith only [hp]) (fun _ h => bend_exterior hp hk he
          (interior hw s.hm hi h)) ξ).trans ?_
      field_simp
      norm_num
    _ = _ := by rw [← sum_mul,weight_sum s.hn hw s.hm s.hnw,one_mul]

end Lumen.Intervals
end
