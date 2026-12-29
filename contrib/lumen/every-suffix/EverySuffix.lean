import DeepTrial

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Every
open Niceness Finset Lumen.Deep

variable {p Q s δ L a y e h₀ r u : ℕ} {A : Finset ℕ}

/-- Lower acceptance is evaluated on the uncorrected e with only the visible shift. -/
def lowerOK (p Q s δ h₀ e : ℕ) (A : Finset ℕ) :=
  ∀ i < s-3*δ, dig (p*Q) (W p Q s δ e h₀) i ∈ A

/-- The correction and the suffix are fixed outside the public quantifier. -/
def works (p Q s δ y r L h₀ e u : ℕ) (A : Finset ℕ) :=
  u < p*Q-1 ∧ ∀ h < p^(2*s)*Q^(2*δ), h ≡ h₀ [MOD p^(s+(s-3*δ))] →
    passes p Q s δ y r h (e+p^(3*s-3*δ)*u) L A

/-- Representative even when h₀ was supplied unreduced. -/
theorem representative (hp : 0 < p) (hq : 0 < Q) (s δ h₀ : ℕ) :
    ∃ h < p^(2*s)*Q^(2*δ), h ≡ h₀ [MOD p^(s+(s-3*δ))] := by
  exact ⟨_,Nat.mod_lt h₀ (Nat.mul_pos (pow_pos hp _) (pow_pos hq _)),
    (Nat.mod_modEq _ _).of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)⟩

/-- Any successful correction in range has to be the trial's residue choice. -/
theorem unique (hp : 0 < p) (hq : 0 < Q) (hb : 1 < p*Q) {v : ℕ}
    (hu : works p Q s δ y r L h₀ e u A) (hv : works p Q s δ y r L h₀ e v A) :
    u = v := by
  obtain ⟨h,hh,he⟩ := representative hp hq s δ h₀
  have hr := ((hu.2 h hh he).2.1).trans (hv.2 h hh he).2.1.symm
  have hc : (p*Q-1).Coprime (p*Q) :=
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ p*Q)).mpr (Nat.coprime_one_right _)).symm
  have hQ := (hc.of_dvd_right (dvd_mul_left Q p)).pow_right (s-δ)
  have hP := (hc.of_dvd_right (dvd_mul_right p Q)).pow_right (3*s-3*δ)
  have heq := Nat.ModEq.add_left_cancel' e (Nat.ModEq.cancel_left_of_coprime hQ.gcd_eq_one hr)
  exact (Nat.ModEq.cancel_left_of_coprime hP.gcd_eq_one heq).eq_of_lt_of_lt hu.1 hv.1

/-- The per-value guarantee requested in the review of C4.58.
    There is no hypothesis of membership in a chosen subset. -/
theorem per_value (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hs : 0 < s) (hb : p*Q = 10*s)
    (hd : 3*δ ≤ s) (hfit : (p*Q)*p^(2*s) ≤ Q^δ*p^(3*δ))
    (hy : p.Coprime y) (ha : a ≡ Q^δ*y [MOD p^s])
    (bins : Bins p Q L A) (r : ℕ)
    (hlt : e < p^(3*s-3*δ)) (he : e ≡ a [MOD p^(2*s)])
    (hl : lowerOK p Q s δ h₀ e A) :
    ∃! u, works p Q s δ y r L h₀ e u A := by
  obtain ⟨u,hu,hue,hur,_,hub⟩ := complete hp hq (by omega) hd hfit hlt r
  let η := e+p^(3*s-3*δ)*u
  have hη : η ≡ a [MOD p^(2*s)] := (hue.of_dvd (pow_dvd_pow _ (by omega))).trans he
  have hc := (hη.of_dvd (pow_dvd_pow _ (by omega : s ≤ 2*s))).trans ha
  have hunit := unit_of_congr (hc.of_dvd (by simpa using pow_dvd_pow p hs))
    ((co.pow_right δ).mul_right hy)
  suffices ok : works p Q s δ y r L h₀ e u A from
    ⟨u,ok,fun _ hv => unique hp hq (by omega) hv ok⟩
  refine ⟨hu,?_⟩
  intro h hh hh'
  obtain ⟨S,hn,hS⟩ := shift_count hp hq co h3 hunit hd hh bins
  refine ⟨hub,hur,hunit,S,hn,?_⟩
  intro H hmem
  obtain ⟨hf,_,ht⟩ := hS H hmem
  refine ⟨hf,?_⟩
  intro x hx
  refine ⟨low_power co hd hc x,?_⟩
  have hlen : rootLen (p*Q) = 2*s := by unfold rootLen; omega
  rw [window co hq hd hlen hx,low_eq (Nat.mod_modEq _ _)]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  by_cases hlo : i < s-3*δ
  · have hm := bottom co le_rfl hue (hf.2.1.trans hh')
    exact (digit_eq hm hlo).symm ▸ hl i hlo
  · exact ht i (by omega) (List.mem_range.mp hi)

end Lumen.Every
