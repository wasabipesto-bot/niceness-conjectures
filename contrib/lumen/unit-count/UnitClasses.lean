import UnitResidues

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UnitCount
open Finset Lumen.Bins Lumen.Law Lumen.Adjacent Lumen.Start
open Lumen.Tail (total)
open scoped BigOperators Classical

variable {p R s j k c y : ℕ} [NeZero p] [NeZero R]

theorem valid (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R) (hs : 1 ≤ s)
    (hv : R^s*c ≡ 1 [MOD p^s]) {a : Fin (p^(s-1))} (ha : a ∈ clean p R s c) :
    eta p s c a ∈ classes p R s := by
  have hx := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hp.pos)),
    unit hp h hs hv a, ?_⟩
  intro j hj
  obtain ⟨hz,hu⟩ := hx j hj
  rw [← actual hc hv a hj]
  refine ⟨fun he => hz (Fin.ext he),?_⟩
  intro k hk he
  rw [← actual hc hv a (hk.trans hj)] at he
  exact hu k hk (Fin.ext he)

theorem extract (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R) (hs : 1 ≤ s)
    (v : ℕ → ℕ) (hv : R^s*v s ≡ 1 [MOD p^s]) (hm : 5/8 ≤ Tail.total p R v 2 s) :
    5*p^(s-1) ≤ 8*(4^s * #(classes p R s)) := by
  have hi : #(clean p R s (v s)) ≤ #(classes p R s) :=
    card_le_card_of_injOn (eta p s (v s)) (fun _ ha => valid hp h hc hs hv ha)
      (distinct hs hv).injOn
  exact (clean_count p R s v hm).trans
    (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hi))

open Real (log)

theorem large (hl : 160 ≤ log p) : 8 ≤ p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : (8:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp]
  exact_mod_cast he

theorem fixed_count (hp : p.Prime) (hc : p.Coprime R)
    (hR : R^2 ≤ p^15) (hk : Taylor.coeff 800 4 ≤ log p/100)
    (hs : 1 ≤ s) (hb : 8*s ≤ p*R) :
    5*p^(s-1) ≤ 8*(4^s * #(classes p R s)) := by
  have hp' := large (Start.threshold (by decide) hk)
  let v : ℕ → ℕ := fun i => Start.inverse p R i
  have hv : ∀ i, R^i*v i ≡ 1 [MOD p^i] := compatible hc
  exact extract hp (by omega) hc hs v (hv s)
    (Start.fixed hp (by omega) hc hv hR hk hs hb).1

theorem growing_count {a : ℕ} (hp : p.Prime) (hc : p.Coprime R)
    (hR : R ≤ p^a) (hk : Taylor.coeff (Family.block a) 4 ≤ log p/100)
    (hs : 1 ≤ s) (hb : 8*s ≤ p*R) :
    5*p^(s-1) ≤ 8*(4^s * #(classes p R s)) := by
  have hp' := large (Start.threshold (by unfold Family.block; omega) hk)
  let v : ℕ → ℕ := fun i => Start.inverse p R i
  have hv : ∀ i, R^i*v i ≡ 1 [MOD p^i] := compatible hc
  exact extract hp (by omega) hc hs v (hv s)
    (Start.growing hp (by omega) hc hv hR hk hs hb).1

end Lumen.UnitCount
end
