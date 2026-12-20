import ArcPair

/- Contributor: Lumen, model GPT-6. A progression of candidate cube pairs. -/
namespace Lumen.CubePair
open Lumen.Address F12S WeylTop

theorem start {t : ℕ} (ht : Odd t) (ht' : 0 < t) (e A g lo : ℤ)
    (he : e = 1 ∨ e = -1) :
    ∃ p : ℤ, lo ≤ p ∧ p < lo+t ∧
      ∀ n : ℤ, (t : ℤ) ∣ 2*e*(2*(p+t*n)+g-1)+A := by
  have hc : Nat.Coprime 4 t := (Nat.coprime_two_left.mpr ht).pow_left 2
  obtain ⟨u,v,hu⟩ : IsCoprime (4 : ℤ) t := Nat.isCoprime_iff_coprime.mpr hc
  let C := 2*e*(g-1)+A
  let r := -u*e*C-lo
  let q := r/(t : ℤ)
  have hh : (0 : ℤ) < t := by omega
  have h := Int.emod_nonneg r hh.ne'
  have h' := Int.emod_lt_of_pos r hh
  refine ⟨lo+r%t, by omega, by omega, fun n => ⟨v*C+4*e*(n-q), ?_⟩⟩
  have hr : r%(t : ℤ) + t*q = -u*e*C-lo := Int.emod_add_mul_ediv _ _
  have hs : e^2 = 1 := by rcases he with rfl|rfl <;> norm_num
  linear_combination 4*e*hr - C*hu - 4*u*C*hs

noncomputable def U (m x : ℕ) (k : ℤ) := ((m : ℝ)+1)*(phase m x k/m)

theorem displacement {m x t : ℕ} (hm : 0 < m) (k g e A : ℤ)
    (hg : 2*(t : ℤ)*g = m)
    (hx : (x : ℤ)^3 = 2*(m : ℤ)*A+8*e)
    (hr : (t : ℤ) ∣ 2*e*(2*k+g-1)+A) :
    ∃ q : ℤ, U m x (k+g) = U m x k + e * (8*((m : ℝ)+1)*g/(m : ℝ)^2) +
      ((((m : ℤ)+1)*q : ℤ) : ℝ) := by
  obtain ⟨y,hy⟩ := hr
  have hu : (x : ℤ)^3 * (2*k+g-1) * g + 4*A*g =
      2*m*(A*(2*k+g-1)*g + y) := by
    linear_combination (2*k+g-1)*g*hx + 4*g*hy + 2*y*hg
  have hu' : (x : ℝ)^3 * (2*k+g-1) * g + 4*A*g =
      2*m*((A : ℝ)*(2*k+g-1)*g + y) := by exact_mod_cast hu
  have hx' : (x : ℝ)^3 = 2*(m : ℝ)*A+8*e := by exact_mod_cast hx
  refine ⟨A*(2*k+g-1)*g+y, ?_⟩
  unfold U phase
  push_cast
  field_simp
  linear_combination (m : ℝ)^2*hu' + 2*(m : ℝ)*g*hx'

theorem injection {m x : ℕ} (hm : 16000000 ≤ m) (h₁ : 1 ≤ x) (hx : x < m)
    (h : Long (m+1) x) :
    ∃ lo : ℤ, ∀ i j : ℤ, lo ≤ i → i < j → j ≤ lo + (bar m : ℤ) - 7 →
      ⌊U m x i⌋ % ((m : ℤ)+1) ≠ ⌊U m x j⌋ % ((m : ℤ)+1) := by
  unfold Long at h
  rw [Nat.add_sub_cancel] at h
  have he (i : ℤ) : ⌊U m x i⌋ % ((m : ℤ)+1) = C70.lab m ((x : ℤ)^3) i := by
    rw [← cube_eq (by omega), Lumen.FiniteSquare.digit_mod]
    rfl
  rcases h with h|h
  · obtain ⟨v,hv,_,h⟩ := h
    refine ⟨-(bar m : ℤ), fun i j hi hij hj => ?_⟩
    rw [he,he]
    exact C70.lowOK_inj m x v (by omega) h₁ hx h i j (by omega) hij (by omega)
  · have hb : 8 ≤ bar m := by unfold bar cdiv; omega
    rcases h with h|⟨u,hu,_,h⟩
    · omega
    refine ⟨2, fun i j hi hij hj => ?_⟩
    rw [he,he]
    apply C70.highOK_inj m x u (by omega) h₁ hx h i j _ hij (by omega)
    unfold lead0
    split_ifs <;> omega


def T (m t : ℕ) := m / (100*t)

theorem force {m x t : ℕ} (hm : 16000000 ≤ m) (ht : 7 ≤ t) (ho : Odd t)
    (hbig : 1000000*t^2 ≤ m) (e A g : ℤ)
    (he : e = 1 ∨ e = -1) (hg : 2*(t : ℤ)*g = m)
    (hr : (x : ℤ)^3 = 2*(m : ℤ)*A+8*e) (h₁ : 1 ≤ x) (hx : x < m)
    (h : Long (m+1) x) :
    ∃ p : ℤ, 1/6 ≤ ‖Fejer.tent (T m t) (T m t)
      (fun n => detect (U m x (p+t*n) - (1/2 + (e : ℝ)*5/24)))‖ := by
  obtain ⟨lo,hw⟩ := injection hm h₁ hx h
  obtain ⟨p,hp,hp',hdiv⟩ := start ho (by omega) e A g lo he
  have ht' : (7 : ℤ) ≤ t := by omega
  have hg' : 0 < g := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2 : ℤ)*t by positivity) hn]
  have hg'' : 14*g ≤ m := by nlinarith
  have htm : 1000*t ≤ m := by nlinarith
  have hT : 0 < T m t := Nat.div_pos (by omega) (by omega)
  have hT' : 100*(t : ℤ)*T m t ≤ m := by
    exact_mod_cast (Nat.mul_div_le m (100*t))
  have hd : 8*((m : ℝ)+1)*g/(m : ℝ)^2 ≤ 7/12 := by
    have hm' : (16000000 : ℝ) ≤ m := by exact_mod_cast hm
    have hh : 14*(g : ℝ) ≤ m := by exact_mod_cast hg''
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (m : ℝ)+1 by positivity)]
  refine ⟨p, mean hT _ ?_⟩
  intro i j hi hj
  let n : ℤ := T m t + (i : ℤ) - j
  let k := p+t*n
  obtain ⟨q,hq⟩ := displacement (by omega : 0 < m) k g e A hg hr (hdiv n)
  have hn : 0 < n := by unfold n; omega
  have hn' : n ≤ 2*(T m t : ℤ) := by unfold n; omega
  have hk : lo ≤ k := by unfold k; exact le_trans hp (le_add_of_nonneg_right (by positivity))
  have hku : k+g ≤ lo + (bar m : ℤ)-7 := by
    have hb : m ≤ 10 * bar m := by unfold bar cdiv; omega
    have hs : 50*((t : ℤ)*n) ≤ m := by
      nlinarith [mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg t)]
    unfold k
    omega
  exact carry_arc he (by positivity) hd hq (hw k (k+g) hk (by omega) hku)

#print axioms force
end Lumen.CubePair
