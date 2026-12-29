import Classes

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

def digit (b i x : ℕ) := x / b^i % b

theorem extend {b j x y : ℕ} (h : x ≡ y [MOD b^j]) (e : digit b j x = digit b j y) :
    x ≡ y [MOD b^(j+1)] := by
  rw [pow_succ]
  unfold Nat.ModEq
  apply recover (M := b^j)
  · unfold Nat.ModEq
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]
    exact h
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self]
    exact e

theorem earlier {b i u x y : ℕ} (hi : i < u) (h : x ≡ y [MOD b^u]) :
    digit b i x = digit b i y := by
  have e := h.of_dvd (pow_dvd_pow b (show i+1 ≤ u from hi))
  rw [pow_succ] at e
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / b^i) e

theorem later {b i j x y : ℕ} (hi : i < j) (h : x / b^(i+1) = y / b^(i+1)) :
    digit b j x = digit b j y := by
  have e := congrArg (· / b^(j-(i+1))) h
  simp only [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hi] at e
  unfold digit
  rw [e]

theorem expand {p R M u x y : ℕ} (hc : M.Coprime p) (hd : R^u ∣ M)
    (h : x ≡ y [MOD M]) (e : x%p^u = y%p^u) : x ≡ y [MOD (p*R)^u] := by
  rw [mul_pow, mul_comm]
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right u)).mp ⟨h,e⟩).of_dvd
    (mul_dvd_mul_right hd _)

/-- When the digit at j is determined by the earlier digits on S,
    store just j free low p-digits and one quotient. -/
theorem early {p R M T a j L : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hm : 0 < M) (hc : M.Coprime p) (hd : R^j ∣ M)
    (ht : T ≤ L * (M*p^(j+1))) (hs : S ⊆ band T M a)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD (p*R)^j] →
      digit (p*R) j x = digit (p*R) j y) :
    #S ≤ p^j * L := by
  let f : ℕ → ℕ × ℕ := fun x => (x%p^j, x/(M*p^(j+1)))
  have h : #S ≤ #(range (p^j) ×ˢ range L) := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
          (lt_of_lt_of_le (mem_band.mp (hs hx)).1 ht))⟩
    · intro x hx y hy he
      have hxy := (mem_band.mp (hs hx)).2.trans (mem_band.mp (hs hy)).2.symm
      have low := expand hc hd hxy (congrArg Prod.fst he)
      have next := extend low (hf x hx y hy low)
      exact recover ((Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right (j+1))).mp
        ⟨hxy,next.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right p R) _)⟩) (congrArg Prod.snd he)
  simpa using h

/-- The two free pieces are a low residue and all digits above j.
    Once these determine digit j, only one progression in [0,b^j) remains. -/
theorem high {b M U n a j L : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (hm : 0 < M) (hu : 0 < U) (hc : M.Coprime U) (hj : j < n)
    (ht : b^j ≤ L * (M*U)) (hs : S ⊆ band (b^n) M a)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x%U = y%U → x / b^(j+1) = y / b^(j+1) →
      digit b j x = digit b j y) :
    #S ≤ U * (b^(n-(j+1)) * L) := by
  let f : ℕ → ℕ × ℕ × ℕ := fun x => (x%U, x/b^(j+1), (x%b^j)/(M*U))
  have h : #S ≤ #(range U ×ˢ (range (b^(n-(j+1))) ×ˢ range L)) := by
    apply card_le_card_of_injOn f
    · intro x hx
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu),mem_product.mpr ⟨?_,?_⟩⟩
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < b^(j+1))).mpr
        rw [← pow_add, Nat.sub_add_cancel hj]
        exact (mem_band.mp (hs hx)).1
      · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < M*U)).mpr
          (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) ht))
    · intro x hx y hy he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h₁,h₂,h₃⟩ := he
      have hxy := (mem_band.mp (hs hx)).2.trans (mem_band.mp (hs hy)).2.symm
      have hq : x / b^j = y / b^j := recover (M := b) (hf x hx y hy h₁ h₂)
        (by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]; exact h₂)
      have e : x%b^j ≡ y%b^j [MOD M*U] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (b^j * (x/b^j)))
        rw [Nat.mod_add_div, hq, Nat.mod_add_div]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hxy,h₁⟩
      exact recover (M := b^j) (recover e h₃) hq
  simpa using h

end Lumen.Narrow
