import OldPayoff
import Shared

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

open Lumen.Energy (words)
variable {r' k' m' c c' : ℕ}

/-- Pre-projection-error comparison at a fixed lower root. The payoff at the
    shorter depth only sees the shared prefix. The first payoff can see more. -/
theorem across (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m') (hp : p/2 + 2*(n+1) + 1 ≤ p)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ)
    (F G : Path p R → ℂ) (hf : ∀ d, 0 ≤ (F d).re)
    (hg : ∀ d e, agree d e (2*(r+k+n)) → G d = G e) :
    let x := low p R r m c y
    let w := words p R r m c y
    let M := mass (path x w) (2*r+2*k)
    (paid p R r m k c y (n+1) F - paid p R r' m' k' c' y n G).re ≤
      ((M : ℂ)*run x (mask x (k+n) (fun z => F (path x z) - G (path x z))) (n+1) k w).re := by
  intro x w M
  have ht : k+n < m := by omega
  rw [← prefix_law hc he ht.le hk'.le hi hi' y G hg]
  apply increment hc x w ht hp (fun z => F (path x z)) (fun z => G (path x z)) (fun z => hf _)
  intro u a b
  apply hg
  rw [show 2*(r+k+n) = 2*r+2*(k+n) by omega]
  exact freeze x u ht.le a b

/-- A single signed exponential as at the start of C4.36 §6. -/
theorem exponential (hc : p.Coprime R) (he : r+k = r'+k')
    (hk : k+n+1 = m) (hk' : k'+n = m') (hp : p/2 + 2*(n+1) + 1 ≤ p)
    (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hi' : R^(r'+m')*c' ≡ 1 [MOD p^(r'+m')]) (y : ℕ)
    (A Z : Path p R → ℝ) (s : ℝ)
    (ha : ∀ d e, agree d e (2*(r+k+n)) → A d = A e) :
    let x := low p R r m c y
    let w := words p R r m c y
    let M := mass (path x w) (2*r+2*k)
    (paid p R r m k c y (n+1) (fun d => ↑(Real.exp (s*(A d + Z d)))) -
      paid p R r' m' k' c' y n (fun d => ↑(Real.exp (s*A d)))).re ≤
      ((M : ℂ)*run x (mask x (k+n) (fun z =>
        let d := path x z
        ↑(Real.exp (s*A d) * (Real.exp (s*Z d) - 1)))) (n+1) k w).re := by
  intro x w M
  have e (d : Path p R) :
      (↑(Real.exp (s*A d) * (Real.exp (s*Z d) - 1)) : ℂ) =
      ↑(Real.exp (s*(A d + Z d))) - ↑(Real.exp (s*A d)) := by
    rw [mul_add,Real.exp_add,mul_sub,mul_one,Complex.ofReal_sub]
  simp only [e]
  exact across hc he hk hk' hp hi hi' y
    (fun d => ↑(Real.exp (s*(A d + Z d)))) (fun d => ↑(Real.exp (s*A d)))
    (fun d => (Real.exp_pos _).le) (by intro d e h; rw [ha d e h])

end Lumen.Continue
end
