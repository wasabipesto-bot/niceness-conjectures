import Loss

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

theorem place {w M d L : ℕ} (hw : w < M) (hd : d < L) :
    w+M*d < M*L ∧ (w+M*d)%M = w ∧ (w+M*d)/M = d := by
  have hm : 0 < M := by omega
  have h := Nat.mul_le_mul_left M hd
  rw [Nat.mul_succ] at h
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hw, zero_add]
  omega

/-- Projection from the full ordinary class, for an arbitrary prefix event P. -/
theorem fibres {p R s : ℕ} (n C : ℕ) (hp : 0 < p) (hr : 0 < R) (hc : R.Coprime p)
    (hs : s < R) (P : ℕ → Prop) :
    #((words p R (n+1) 1 C).filter fun x => P (x%(p*R)^n) ∧ digit (p*R) n x % R = s) =
      #((words p R n R (residue p R n C s)).filter P) * p := by
  let B := p*R
  let U := B^n
  have hu : 0 < U := by unfold U B; positivity
  have hb : R ∣ B := dvd_mul_left R p
  let A := (words p R n R (residue p R n C s)).filter P
  change _ = #A * p
  rw [show #A * p = #(A ×ˢ range p) by rw [card_product,card_range]]
  symm
  apply card_bij (fun wi _ => wi.1 + U*(s + R*wi.2))
  · rintro ⟨w,i⟩ h
    obtain ⟨hw,hi⟩ := mem_product.mp h
    obtain ⟨hm,ev⟩ := mem_filter.mp hw
    rw [← prescribed _ _ _ _ _ hr] at hm
    obtain ⟨hw',fit⟩ := mem_filter.mp hm
    have hwlt : w < U := (mem_band.mp hw').1
    obtain ⟨h₁,h₂,_⟩ := place hs (mem_range.mp hi)
    rw [mul_comm R p] at h₁
    obtain ⟨h₃,h₄,h₅⟩ := place hwlt h₁
    refine mem_filter.mpr ⟨mem_band.mpr ⟨?_,?_⟩,?_,?_⟩
    · rw [pow_succ]
      exact h₃
    · rw [mul_one]
      exact (completion hr hc hs fit _).mpr h₂
    · change P ((w+U*(s+R*i))%U)
      rwa [h₄]
    · change (w+U*(s+R*i))/U%B%R = s
      rwa [h₅, Nat.mod_mod_of_dvd _ hb]
  · rintro ⟨w,i⟩ h ⟨v,j⟩ h' e
    have get : ∀ z ∈ A, z < U := fun z hz => (mem_band.mp (mem_filter.mp hz).1).1
    have e₁ := get _ (mem_product.mp h).1
    have e₂ := get _ (mem_product.mp h').1
    change w+U*(s+R*i) = v+U*(s+R*j) at e
    have ew := congrArg (· % U) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e₁, Nat.mod_eq_of_lt e₂] at ew
    rw [ew] at e
    have ej := Nat.eq_of_mul_eq_mul_left hr
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hu (Nat.add_left_cancel e)))
    exact Prod.ext ew ej
  · intro x hx
    obtain ⟨hm,ev,off⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_band.mp hm
    rw [mul_one] at h₂
    rw [pow_succ, mul_comm] at h₁
    have hxlt : x/U < B := (Nat.div_lt_iff_lt_mul hu).mpr h₁
    change x/U%B%R = s at off
    rw [Nat.mod_mod_of_dvd _ hb] at off
    have fit : fits p R n C (x/U) (x%U) := by
      change x%U + U*(x/U) ≡ C [MOD R^(n+1)]
      rwa [Nat.mod_add_div]
    have fit' : fits p R n C s (x%U) := by
      have e : s ≡ x/U [MOD R] := (Nat.mod_eq_of_lt hs).trans off.symm
      exact ((Lumen.Offset.offset hr hc).mpr e).trans fit
    refine ⟨(x%U,x/U/R),mem_product.mpr ⟨mem_filter.mpr ⟨?_,ev⟩,?_⟩,?_⟩
    · apply mem_band.mpr
      rw [← pow_succ]
      exact ⟨Nat.mod_lt _ hu,(mem_shift (by positivity)).mpr fit'⟩
    · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr hxlt)
    · change x%U + U*(s+R*(x/U/R)) = x
      rw [← off,Nat.mod_add_div,Nat.mod_add_div]

end Lumen.Narrow
