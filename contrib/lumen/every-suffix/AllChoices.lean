import EverySuffix

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Every
open Niceness Finset Lumen.Deep
open scoped Classical

variable {p Q s δ L a y e h₀ r u : ℕ} {A : Finset ℕ}

/-- Nonempty top success forces the lower test, including on the original e. -/
theorem necessary (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (hb : p*Q = 10*s) (hd : 3*δ ≤ s) (hL : 0 < L)
    (hw : works p Q s δ y r L h₀ e u A) : lowerOK p Q s δ h₀ e A := by
  obtain ⟨h,hh,he⟩ := representative hp hq s δ h₀
  obtain ⟨_,_,_,S,hn,hS⟩ := hw.2 h hh he
  obtain ⟨H,hH⟩ := card_pos.mp ((pow_pos hL _).trans_le hn)
  obtain ⟨hf,ht⟩ := hS H hH
  have ok := (ht H .rfl).2
  have hlen : rootLen (p*Q) = 2*s := by unfold rootLen; omega
  rw [window co hq hd hlen (Nat.ModEq.refl H),low_eq (Nat.mod_modEq _ _)] at ok
  have hu : e+p^(3*s-3*δ)*u ≡ e [MOD p^(2*s+(s-3*δ))] := by
    rw [Nat.add_modEq_left_iff,show 2*s+(s-3*δ) = 3*s-3*δ by omega]
    exact dvd_mul_right _ _
  have hbot := bottom co le_rfl hu (hf.2.1.trans he)
  intro i hi
  exact ok _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),digit_eq hbot hi⟩)

/-- All the candidates accepted in the first zone, with no choice of witnesses. -/
noncomputable def choices (p Q s δ h₀ a : ℕ) (A : Finset ℕ) :=
  (range (p^(3*s-3*δ))).filter fun e =>
    e ≡ a [MOD p^(2*s)] ∧ lowerOK p Q s δ h₀ e A

theorem mem_choices :
    e ∈ choices p Q s δ h₀ a A ↔
      e < p^(3*s-3*δ) ∧ e ≡ a [MOD p^(2*s)] ∧ lowerOK p Q s δ h₀ e A := by
  simp only [choices,mem_filter,mem_range]

theorem count (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hs : 0 < s) (hd : 3*δ ≤ s)
    (ha : p.Coprime a) (hlt : a < p^(2*s)) (bins : Bins p Q L A) (h₀ : ℕ) :
    L^(s-3*δ) ≤ (choices p Q s δ h₀ a A).card := by
  obtain ⟨E,hE,he⟩ := suffix_count hp hq co h3 hs ha hlt bins δ h₀
  refine hE.trans (card_le_card ?_)
  intro e hem
  rw [mem_choices,show 3*s-3*δ = 2*s+(s-3*δ) by omega]
  exact he e hem

theorem exact_choices (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hs : 0 < s) (hb : p*Q = 10*s)
    (hd : 3*δ ≤ s) (hfit : (p*Q)*p^(2*s) ≤ Q^δ*p^(3*δ))
    (hy : p.Coprime y) (ha : a ≡ Q^δ*y [MOD p^s])
    (bins : Bins p Q L A) (hL : 0 < L) (r : ℕ) :
    e ∈ choices p Q s δ h₀ a A ↔
      e < p^(3*s-3*δ) ∧ e ≡ a [MOD p^(2*s)] ∧
      ∃! u, works p Q s δ y r L h₀ e u A := by
  rw [mem_choices]
  constructor
  · rintro ⟨hlt,he,hl⟩
    exact ⟨hlt,he,per_value hp hq co h3 hs hb hd hfit hy ha bins r hlt he hl⟩
  · rintro ⟨hlt,he,u,hw,_⟩
    exact ⟨hlt,he,necessary hp hq co hb hd hL hw⟩

end Lumen.Every
