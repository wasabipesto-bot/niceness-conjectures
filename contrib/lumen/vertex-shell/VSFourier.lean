import VSScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

theorem cost_bound {H : ℕ} {L : ℝ} (hK : 0 < K) (hR : 1 ≤ R)
    (he : R^3 = K) (hp : 0 < H) (ha : R ≤ 20*H)
    (h1 : 1/(8*R^2) ≤ √(H*L)) (h2 : √(H*L) ≤ 1/R) :
    cost (2*(2*K)+1) H (2*(2*K)) L ≤ 105*π^2 * R^2 := by
  have hr : 0 < R := by linarith
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs : 0 < √(H*L) := lt_of_lt_of_le (by positivity) h1
  have a : (2*(2*(K:ℝ))+1)/H ≤ 100*R^2 := by
    rw [div_le_iff₀ hh]
    linarith only [hk,he,mul_le_mul_of_nonneg_right ha (sq_nonneg R)]
  have b : 8*(2*(2*(K:ℝ)))*√(H*L) ≤ 32*R^2 := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp h2) (sq_nonneg R)]
  have c : 36/√(H*L) ≤ 288*R^2 := by
    rw [div_le_iff₀ hs]
    linarith only [(div_le_iff₀ (by positivity : 0 < 8*R^2)).mp h1]
  unfold cost
  push_cast
  rw [show 105*π^2 * R^2 = π^2/4 * (420*R^2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [a,b,c]) (by positivity)

theorem fourier_bound {s : Finset ℤ} (hK : 0 < K) (hR : 20 ≤ R) (he : R^3 = K)
    (hb : 1/R ≤ β) (hb' : β ≤ 1) (hs : ∀ u ∈ s, Resonant K R β u v) :
    (#s:ℝ) ≤ 105*π^2 * R^2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  have hr : 0 < R := by linarith only [hR]
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hv := (hs u hu).2.2.1
  have hv' : 0 < |(v:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hv)
  obtain ⟨H,hH,ha,hbH,hd⟩ := cutoff (β:=β) hR
  have h12 := curvature hr he hb hb' (hs u hu)
  have hR' : 1 ≤ R := by linarith only [hR]
  have hl : 0 < 2*β/(3*|(v:ℝ)|) := by positivity
  obtain ⟨h3,h4⟩ := roots hR' ha hbH hl h12.1 h12.2
  have hm : 0 < 2*K := Nat.mul_pos (by decide) hK
  have hc := vertex_count (s:=s) hm hp hv hH hd
    (fun j hj => ⟨(bounds (hs j hj)).1,(hs j hj).2.2.2.2.2⟩)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  exact hc.trans (cost_bound hK hR' he hH ha h3 h4)

end Lumen.Shell
end
