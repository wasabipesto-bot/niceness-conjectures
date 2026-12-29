import RootPair

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Energy Lumen.Bins Lumen.Law
open scoped BigOperators Classical

variable {p R r m k r' m' k' n c c' : ℕ} [NeZero p] [NeZero R]

/-- The weighted draw for n pairs after the fixed lower root y. -/
def paid (p R r m k c y n : ℕ) [NeZero p] [NeZero R] (F : Path p R → ℂ) :=
  (mass (rootPath p R r m c y) (2*r+2*k) : ℂ) *
    draw (low p R r m c y) (fun z => F (path (low p R r m c y) z)) n k (words p R r m c y)

theorem prefix_law (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n ≤ m) (hk' : k'+n ≤ m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ)
    (F : Path p R → ℂ) (hf : ∀ d e, agree d e (2*(r+k+n)) → F d = F e) :
    paid p R r m k c y n F = paid p R r' m' k' c' y n F := by
  unfold paid rootPath
  rw [← stopped _ _ hk, ← stopped _ _ hk', ← he]
  exact common hc he hk hk' hi hi' y (fun d => (mass d (2*(r+k+n)) : ℂ) * F d)
    (fun d e h => by rw [mass_eq h, hf d e h])

/-- In particular take the first n pairs of the n+1 draw and the entire n draw.
    F is any function of the shared string, with no boundedness assumption. -/
theorem adjacent (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ)
    (F : (Fin (2*(r+k+n)) → Letter p R) → ℂ) :
    paid p R r m k c y n (fun d => F (part d 0 (2*(r+k+n)))) =
    paid p R r' m' k' c' y n (fun d => F (part d 0 (2*(r+k+n)))) := by
  apply prefix_law hc he (by omega) hk'.le hi hi' y
  intro d e h
  congr 1
  funext a
  exact h _ (by omega)

/-- Unused alphabet at every deadline, clipped to i pairs. -/
def history (i : ℕ) (d : Path p R) (t : ℕ) := univ.filter (fresh d (2*min i t))

theorem history_eq {d e : Path p R} {i : ℕ} (hd : agree d e (2*i)) :
    history i d = history i e := by
  funext t
  ext a
  simp only [history, mem_filter, mem_univ, true_and, fresh]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [hd j (by omega)]

theorem deadlines (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m')
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (a₀ : ℕ)
    (F : (ℕ → Finset (Letter p R)) → ℂ) :
    (𝔼 h : Fin (p^(r+k-1)),
      paid p R r m k c (a₀+p*h.val) n (fun d => F (history (r+k+n) d))) =
    drawn p R r' m' k' c' a₀ (fun x w => F (leftAt x w)) := by
  unfold drawn
  rw [← he]
  apply expect_congr rfl
  intro h _
  rw [prefix_law hc he (by omega) hk'.le hi hi' _ _
    (fun _ _ hd => congrArg F (history_eq hd))]
  dsimp only [paid, rootPath, history, leftAt]
  rw [show m'-k'=n by omega, show r+k+n = r'+m' by omega]
  rfl

end Lumen.Adjacent
end
