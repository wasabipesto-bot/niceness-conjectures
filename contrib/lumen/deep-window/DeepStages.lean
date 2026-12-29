import DeepCount

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep
open Niceness Finset

variable {p Q s δ L η h a : ℕ} {A : Finset ℕ}

theorem unit_of_congr {a b : ℕ} (h : a ≡ b [MOD p]) (hu : p.Coprime b) :
    p.Coprime a := by
  apply Nat.Coprime.symm
  unfold Nat.Coprime
  rw [h.gcd_eq]
  exact hu.symm

/-- e starts with 2s digits, including the free middle block. -/
theorem suffix_count (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hs : 0 < s)
    (ha : p.Coprime a) (ha' : a < p^(2*s)) (hb : Bins p Q L A) (δ h : ℕ) :
    ∃ E : Finset ℕ, L^(s-3*δ) ≤ E.card ∧ ∀ e ∈ E,
      e < p^(2*s+(s-3*δ)) ∧ e ≡ a [MOD p^(2*s)] ∧
      ∀ i < s-3*δ, dig (p*Q) (W p Q s δ e h) i ∈ A := by
  let valid (j x : ℕ) := x < p^(2*s+j) ∧ x ≡ a [MOD p^(2*s)]
  let f := fun x => W p Q s δ x h
  have step (j : ℕ) (_ : 0 ≤ j) (hj : j < s-3*δ) (x : ℕ) (hx : valid j x) :
      ∃ H : Fin p → ℕ, (∀ c, valid (j+1) (H c)) ∧ Sweep p Q j (f x) (fun c => f (H c)) := by
    let H (c : Fin p) := x + p^(2*s+j)*c.val
    have hu := unit_of_congr (hx.2.of_dvd
      (by simpa using pow_dvd_pow p (show 1 ≤ 2*s by omega))) ha
    refine ⟨H,?_,suffix_sweep hp hq co h3 hu hj (e := H) (H := fun _ => h)
      (fun _ => .rfl) (fun _ => .rfl)⟩
    intro c
    constructor
    · rw [← add_assoc,pow_succ]
      calc
        H c < p^(2*s+j)*(c.val+1) := by
          rw [mul_add,mul_one,add_comm]
          exact Nat.add_lt_add_right hx.1 _
        _ ≤ _ := Nat.mul_le_mul_left _ c.isLt
    · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by omega)) _)).trans hx.2
  obtain ⟨E,hn,he⟩ := grow hp hq hb step (s-3*δ) le_rfl (by omega)
    (show valid 0 a from ⟨ha',.rfl⟩)
  exact ⟨E,hn,fun e hmem => ⟨(he e hmem).1.1,(he e hmem).1.2,
    fun i hi => (he e hmem).2.2 i (Nat.zero_le i) hi⟩⟩

def fiber (p Q s δ h x : ℕ) :=
  x < p^(2*s)*Q^(2*δ) ∧ x ≡ h [MOD p^(s+(s-3*δ))] ∧ x ≡ h [MOD Q^(2*δ)]

/-- Distinct public shifts, with the entire suffix already fixed. -/
theorem shift_count (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (he : p.Coprime η) (hd : 3*δ ≤ s)
    (hh : h < p^(2*s)*Q^(2*δ)) (hb : Bins p Q L A) :
    ∃ S : Finset ℕ, L^(3*δ) ≤ S.card ∧ ∀ H ∈ S,
      fiber p Q s δ h H ∧ W p Q s δ η H ≡ W p Q s δ η h [MOD (p*Q)^(s-3*δ)] ∧
      ∀ i, s-3*δ ≤ i → i < s → dig (p*Q) (W p Q s δ η H) i ∈ A := by
  let f := W p Q s δ η
  have step (j : ℕ) (hj : s-3*δ ≤ j) (hj' : j < s) (x : ℕ) (hx : fiber p Q s δ h x) :
      ∃ H : Fin p → ℕ, (∀ c, fiber p Q s δ h (H c)) ∧
        Sweep p Q j (f x) (fun c => f (H c)) := by
    obtain ⟨H,lt,_,hc,hk⟩ := shifts hp hq co hj' δ x (fun _ => 0)
    refine ⟨H,?_,shift_sweep hp hq co h3 he hj' hc hk⟩
    intro c
    refine ⟨lt c,?_,(hk c).trans hx.2.2⟩
    refine ((hc c).of_dvd (pow_dvd_pow _ (by omega))).trans (Nat.ModEq.trans ?_ hx.2.1)
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  exact grow hp hq hb (valid := fun _ => fiber p Q s δ h) step (3*δ)
    le_rfl (by omega) ⟨hh,.rfl,.rfl⟩

/-- Exact denominator when the unrevealed coordinates are uniform. -/
theorem fiber_size (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (hd : 3*δ ≤ s) (h : ℕ) :
    ∃ S : Finset ℕ, S.card = p^(3*δ) ∧ ∀ H, H ∈ S ↔ fiber p Q s δ h H := by
  let m := p^(s+(s-3*δ))*Q^(2*δ)
  have hm : 0 < m := Nat.mul_pos (pow_pos hp _) (pow_pos hq _)
  have he : m*p^(3*δ) = p^(2*s)*Q^(2*δ) := by
    unfold m
    rw [mul_right_comm, ← pow_add, show s+(s-3*δ)+3*δ = 2*s by omega]
  let g (u : ℕ) := h%m + m*u
  have hg (u) : g u / m = u := by
    unfold g
    rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (Nat.mod_lt _ hm),zero_add]
  have hi : Function.Injective g := by
    intro a b hh
    rw [← hg a,hh,hg]
  refine ⟨(range (p^(3*δ))).image g,by rw [card_image_of_injective _ hi,card_range],?_⟩
  intro H
  unfold fiber
  rw [Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _), ← he]
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have hlt := (Nat.div_lt_iff_lt_mul hm).mp (show g u / m < p^(3*δ) by rw [hg]; exact mem_range.mp hu)
    exact ⟨by rw [mul_comm m]; exact hlt,
      (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans (Nat.mod_modEq _ _)⟩
  · rintro ⟨hl,hr⟩
    refine mem_image.mpr ⟨H/m,mem_range.mpr (Nat.div_lt_of_lt_mul hl),?_⟩
    unfold g
    rw [← (show H%m = h%m from hr)]
    exact Nat.mod_add_div _ _

end Lumen.Deep
