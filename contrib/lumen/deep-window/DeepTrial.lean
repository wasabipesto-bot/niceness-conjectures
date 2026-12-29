import DeepStages

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep
open Niceness Finset

variable {p Q s δ L a y : ℕ} {A : Finset ℕ}

/-- An initial low seed y and an arbitrary middle block. -/
theorem initial (hp : 0 < p) (Q δ y : ℕ) (ha : a < p^s) :
    Q^δ*y % p^s + p^s*a < p^(2*s) ∧
    Q^δ*y % p^s + p^s*a ≡ Q^δ*y [MOD p^s] := by
  refine ⟨?_,(Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans (Nat.mod_modEq _ _)⟩
  rw [two_mul,pow_add]
  calc
    _ < p^s*(a+1) := by
      rw [mul_add,mul_one,add_comm]
      exact Nat.add_lt_add_left (Nat.mod_lt _ (pow_pos hp _)) _
    _ ≤ _ := Nat.mul_le_mul_left _ ha

/-- A suffix with residue r preserves both words and passes the entire
    window for many shifts, uniformly in the translated prefix. -/
def passes (p Q s δ y r h η L : ℕ) (A : Finset ℕ) :=
  let Y := Q^(s-δ)*η
  Y < (p*Q)^s ∧ Y ≡ r [MOD p*Q-1] ∧ p.Coprime η ∧
  ∃ S : Finset ℕ, L^(3*δ) ≤ S.card ∧ ∀ H ∈ S, fiber p Q s δ h H ∧
    ∀ x, x ≡ H [MOD p^(2*s)*Q^(2*δ)] →
      (∀ d ≥ 2, lowDigits (p*Q) ((x*(p*Q)^s+Y)^d) s =
        lowDigits (p*Q) ((Q^s*y)^d) s) ∧
      ∀ w ∈ joinWindow (p*Q) x Y, w ∈ A

/-- D1–D5 together. E is chosen before the top 3δ digits of h are known.
    For each e, the same u works for every consistent public h. -/
theorem deep_trial (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hs : 0 < s) (hb : p*Q = 10*s)
    (hd : 3*δ ≤ s) (hfit : (p*Q)*p^(2*s) ≤ Q^δ*p^(3*δ))
    (hy : p.Coprime y) (ha : a < p^(2*s)) (ha' : a ≡ Q^δ*y [MOD p^s])
    (bins : Bins p Q L A) (r h₀ : ℕ) :
    ∃ E : Finset ℕ, L^(s-3*δ) ≤ E.card ∧ ∀ e ∈ E,
      e < p^(3*s-3*δ) ∧ e ≡ a [MOD p^(2*s)] ∧
      ∃ u < p*Q-1, ∀ h < p^(2*s)*Q^(2*δ), h ≡ h₀ [MOD p^(s+(s-3*δ))] →
        passes p Q s δ y r h (e+p^(3*s-3*δ)*u) L A := by
  have dv : p ∣ p^s := by simpa using pow_dvd_pow p hs
  have ua := unit_of_congr (ha'.of_dvd dv) ((co.pow_right δ).mul_right hy)
  obtain ⟨E,hn,he⟩ := suffix_count hp hq co h3 hs ua ha bins δ h₀
  refine ⟨E,hn,?_⟩
  intro e hem
  obtain ⟨hlt,heq,hgood⟩ := he e hem
  rw [show 2*s+(s-3*δ) = 3*s-3*δ by omega] at hlt
  obtain ⟨u,hu,hue,hur,_,hub⟩ := complete hp hq (by omega) hd hfit hlt r
  let η := e+p^(3*s-3*δ)*u
  have hη : η ≡ a [MOD p^(2*s)] := (hue.of_dvd (pow_dvd_pow _ (by omega))).trans heq
  have hc := (hη.of_dvd (pow_dvd_pow _ (by omega : s ≤ 2*s))).trans ha'
  have hunit := unit_of_congr (hc.of_dvd dv) ((co.pow_right δ).mul_right hy)
  refine ⟨hlt,heq,u,hu,?_⟩
  intro h hh hh'
  obtain ⟨S,hn',hS⟩ := shift_count hp hq co h3 hunit hd hh bins
  refine ⟨hub,hur,hunit,S,hn',?_⟩
  intro H hmem
  obtain ⟨hf,hl,ht⟩ := hS H hmem
  refine ⟨hf,?_⟩
  intro x hx
  refine ⟨low_power co hd hc x,?_⟩
  have hlen : rootLen (p*Q) = 2*s := by unfold rootLen; omega
  rw [window co hq hd hlen hx,low_eq (Nat.mod_modEq _ _)]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  by_cases hlo : i < s-3*δ
  · have hlo' := hl.trans (bottom co le_rfl hue hh')
    rw [show readout p Q s δ (zeta p Q s δ η H) = W p Q s δ η H from rfl,
        digit_eq hlo' hlo]
    exact hgood i hlo
  · exact ht i (by omega) (List.mem_range.mp hi)

end Lumen.Deep
