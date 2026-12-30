import MassRoom

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable (v : ℕ → ℕ)

theorem fixed_drop (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15) (hd : Depth p d)
    (h : Ready p 1 (9*(800+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hs : 8*s ≤ p*R) (hi : d ≤ i) (hi' : i < s) :
    Drop p R v a₀ 800 i 1000 := by
  obtain ⟨hp',hn,he⟩ := inputs (n:=800) hp (by decide) le_rfl (by decide) h hd
  have hh := (Family.room (by decide) h hd).2
  refine identify v a₀ hc hv (Nat.div_le_self i 100) (Nat.div_le_self (i+1) 100) ?_
  exact Adjacent.fixed_step hp hp' ha ha' hc hR hn (density_ok hs (by omega))
    (by omega) (hv _) (hv _) (hv _) he

theorem growing_drop {a : ℕ} (hp : p.Prime) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^a) (hd : Depth p d)
    (h : Ready p (a+1) ((a+1)*(block a+46))) (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hs : 8*s ≤ p*R) (hi : d ≤ i) (hi' : i < s) :
    Drop p R v a₀ (block a) i (1000*(a+1)) := by
  obtain ⟨hp',hn,he⟩ := inputs (n:=block a) hp (by nlinarith) (by omega) (by nlinarith) h hd
  have he₁ : Depth p i := le_trans hd (by exact_mod_cast hi : (d:ℝ) ≤ i)
  have he₂ : Depth p (i+1) := le_trans hd
    (by exact_mod_cast (show d ≤ i+1 by omega) : (d:ℝ) ≤ ↑(i+1))
  have hb : 1 ≤ block a := by unfold block; omega
  refine identify v a₀ hc hv (Nat.div_le_self i (100*(a+1)))
    (Nat.div_le_self (i+1) (100*(a+1))) ?_
  exact Adjacent.variable_step hp hp' ha ha' hc hR hn (density_ok hs (by omega)) hb rfl rfl
    (Family.large he₁ h (Nat.le_succ _)) (Family.large he₂ h le_rfl) (hv _) (hv _) (hv _) he

end Lumen.Tail
end
