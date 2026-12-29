import Indicated

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Energy Lumen.Bins Lumen.Law
open scoped BigOperators Classical

variable {p R r m k r' m' k' u u' : ℕ} [NeZero p] [NeZero R]

def exposed (r k u : ℕ) (w : DigitWord p R m) :=
  u + (p*R)^r * (w.val % (p*R)^k)

theorem expose_next (r u : ℕ) (w : DigitWord p R m) (hk : k < m) (a : ℕ) :
    exposed r (k+1) u (shift w k a) =
      exposed r k u w + (p*R)^(r+k)*(digit (shift w k a) k).val := by
  have he (v : ℕ) : v % (p*R)^(k+1) =
      v % (p*R)^k + (p*R)^k * (v / (p*R)^k % (p*R)) := by
    have h := Nat.mod_add_div (v % (p*R)^(k+1)) ((p*R)^k)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega)), pow_succ,
      Nat.mod_mul_right_div_self] at h
    exact h.symm
  have ho : (shift w k a).val % (p*R)^k = w.val % (p*R)^k := by
    rw [value, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk.le), mul_assoc, Nat.add_mul_mod_self_left]
  unfold exposed
  rw [he, ho, mul_add, ← add_assoc, pow_add, mul_assoc]
  rfl

/-- Agreement for one slot, allowing different word sizes and split points. -/
structure Related (r k u : ℕ) (w : DigitWord p R m)
    (r' k' u' : ℕ) (w' : DigitWord p R m') : Prop where
  depth : r+k = r'+k'
  first : fits r u w
  second : fits r' u' w'
  same : exposed r k u w = exposed r' k' u' w'

variable {w : DigitWord p R m} {w' : DigitWord p R m'}

theorem permute (hc : p.Coprime R) (hk : k < m) (hk' : k' < m')
    (h : Related r k u w r' k' u' w') :
    ∃ e : Fin p ≃ Fin p, ∀ a : Fin p,
      digit (shift w k a.val) k = digit (shift w' k' (e a).val) k' := by
  have he (d : Letter p R) :
      d ∈ univ.image (fun a : Fin p => digit (shift w k a.val) k) ↔
      d ∈ univ.image (fun a : Fin p => digit (shift w' k' a.val) k') := by
    rw [indicated hc h.first hk d, indicated hc h.second hk' d]
    have hs := h.same
    unfold exposed at hs
    rw [hs, h.depth]
  have hx (a : Fin p) : ∃ b : Fin p, digit (shift w k a.val) k =
      digit (shift w' k' b.val) k' := by
    obtain ⟨b,_,hb⟩ := mem_image.mp ((he _).mp (mem_image.mpr ⟨a,mem_univ _,rfl⟩))
    exact ⟨b,hb.symm⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro a b hab
    apply distinct hc w hk
    dsimp only
    rw [hf a, hf b, hab]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩), hf⟩

theorem keep (h : Related r k u w r' k' u' w') (hk : k < m) (hk' : k' < m')
    {a a' : ℕ} (ha : digit (shift w k a) k = digit (shift w' k' a') k') :
    Related r (k+1) u (shift w k a) r' (k'+1) u' (shift w' k' a') := by
  refine ⟨by have := h.depth; omega, advance h.first hk.le _, advance h.second hk'.le _, ?_⟩
  rw [expose_next _ _ _ hk, expose_next _ _ _ hk', h.same, h.depth, ha]

end Lumen.Adjacent
end
