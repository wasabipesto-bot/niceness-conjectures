import FSTerms

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

theorem share {a z t : ℝ} {n : ℕ} (hm : 0 < (M:ℝ)) (hg : 0 < G)
    (ht : 0 < t) (h : a*z*(4*(M:ℝ))^n*(3*G^10) ≤ t) :
    a * (z/((width M)^n*t)) ≤ 1/(3*G^10) := by
  have hw : 0 < width M := by unfold width; positivity
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold width
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [h]

theorem upper_le (s : Scale X G R D M) (ht : (depth M:ℝ) ≤ G) :
    upper M (2*D) R (width M) ≤ 1/G^10 := by
  have h1 := share (n:=2) s.count_pos s.g_pos s.r_pos (s.first ht)
  have hc := s.second
  have hd := s.third
  rw [← pow_one (4*(M:ℝ))] at hc hd
  have h2 := share (n:=1) s.count_pos s.g_pos (pow_pos s.r_pos 2) hc
  have h3 := share (n:=1) s.count_pos s.g_pos (pow_pos (root_pos s.r_pos) 2) hd
  rw [pow_one] at h2 h3
  unfold upper
  rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*(2*D) = 4*D by ring,mul_add,mul_add]
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  have hg := s.g_pos
  field_simp
  ring

/-- Finite statement with exact ceilings and a bound on the binary length of M. -/
theorem finite_saving (s : Scale X G R D M) (ht : (depth M:ℝ) ≤ G) (hN : R ≤ N)
    (ξ : ℝ) :
    mass M R N ξ (width M) (frequencies (2*D)) ≤ 1/G^10 :=
  (twice_cutoff (s.grid hN) D s.short ξ).trans (upper_le s ht)

/-- Absorb the logarithm using i ≤ b, M ≤ b^i and b³ ≤ G. -/
theorem depth_bound (hb : 2 ≤ b) (hi : i ≤ b) (hm : M ≤ b^i)
    (hg : (b:ℝ)^3 ≤ G) : (depth M:ℝ) ≤ G := by
  have h1 : M < 2^(b*i+1) := calc
    _ ≤ b^i := hm
    _ ≤ (2^b)^i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(b*i) := (pow_mul _ _ _).symm
    _ < _ := by
      rw [pow_succ]
      have h : 0 < (2:ℕ)^(b*i) := by positivity
      omega
  have h2 : depth M ≤ b*i+1 := by
    by_cases h : M = 0
    · simp [depth,h]
    rw [depth,ite_eq_right h]
    exact Nat.log_lt_of_lt_pow h h1
  have h3 : b*i+1 ≤ b^3 := calc
    _ ≤ b^2+1 := by rw [sq]; exact Nat.add_le_add_right (Nat.mul_le_mul_left b hi) _
    _ ≤ b^2*2 := by
      have h : 0 < b^2 := by positivity
      omega
    _ ≤ b^2*b := Nat.mul_le_mul_left _ hb
    _ = _ := (pow_succ _ _).symm
  exact (show (depth M:ℝ) ≤ (b:ℝ)^3 by exact_mod_cast h2.trans h3).trans hg

end Lumen.Saving
end
