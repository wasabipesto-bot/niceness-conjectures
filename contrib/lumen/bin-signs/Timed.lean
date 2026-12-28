import Bridge
import Deadlines

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators
open Lumen.Energy

variable {I : Type} {p R r m c a₀ l k : ℕ} [NeZero p] [NeZero R]

/-- Evaluate the same deadline schedule on the original pair and on each redraw.
    The tuple support and its masses are fixed independently of the root. -/
def timed (p R r m l c a₀ : ℕ) [NeZero p] [NeZero R] (U : Finset (Fin (p*R)))
    (s : Finset I) (w : I → ℝ) (tuple : I → Fin k → Fin (p*R))
    (due : I → Fin k → ℕ) (t u : ℝ) : ℂ :=
  𝔼 h : Fin (p^(r+m-1)),
    let y := a₀ + p*h.val
    let v := words p R r m c y
    let a := low p R r m c y
    let payoff := fun b => tilt U s w (respects tuple due 0) (respects tuple due r)
      t u a (high p R m b)
    (payoff v : ℂ) - 𝔼 j : Draw p m (m-l), (payoff (step p R m (m-l) v j) : ℂ)

theorem schedule (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (U : Finset (Fin (p*R))) (s : Finset I) (w : I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a ≤ 1)
    (tuple : I → Fin k → Fin (p*R)) (due : I → Fin k → ℕ)
    (t u : ℝ) (hu : |u| ≤ 1) {E : ℕ} {ε : ℝ}
    (h : ∀ (g : ℕ → ℂ) (_ : ∀ x, ‖g x‖ ≤ 1) (f : Words p R m → ℂ) (_ : ∀ v, ‖f v‖ ≤ 1),
      ‖original p R r m (m-l) c a₀ g f‖^E ≤ ε) :
    ‖timed p R r m l c a₀ U s w tuple due t u‖^E ≤
      (100^(r+m) * Real.exp (2*|t|))^E * ε := by
  let y (a : Fin (p^(r+m-1))) := a₀ + p*a.val
  let x (a : Fin (p^(r+m-1))) := y a % p^r
  let v (a : Fin (p^(r+m-1))) := words p R r m c (y a)
  let z (a : Fin (p^(r+m-1))) := step p R m (m-l) (v a)
  have ht : Tests x v z E ε := by
    intro g f hg hf
    simpa only [Draw, ← univ_product_univ, expect_product, x, z, v, y, step, original, redraw]
      using h g hg f hf
  have hh := exponential U s w hw hs (respects tuple due 0) (respects tuple due r)
    t u hu (low p R r m c) (high p R m) x v z ht
  simpa only [x, z, v, y, consistent hc hi, timed] using hh

theorem deadlineA {i A : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hm : m = i / (100*(A+1))) (hl : 1 ≤ l) (hd : 2*l+7 ≤ m)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Fin (p*R)))
    (s : Finset I) (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a ≤ 1)
    (tuple : I → Fin k → Fin (p*R)) (due : I → Fin k → ℕ)
    (t u : ℝ) (hu : |u| ≤ 1) :
    ‖timed p R (i-m) m l c a₀ U s w tuple due t u‖^(400*(A+1)) ≤
      (100^i * Real.exp (2*|t|))^(400*(A+1)) * (1 / (p : ℝ)^i) := by
  have hle : m ≤ i := by rw [hm]; exact Nat.div_le_self _ _
  have he : i-m+m = i := by omega
  have hinv : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [he]
  have h := schedule (l := l) hc hinv U s w hw hs tuple due t u hu
    (rateA hp hp' ha ha' hc hR hm hl hd hi)
  rwa [he] at h

theorem deadline400 {i : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hl : 1 ≤ l) (hl' : l ≤ 801) (hd : 160900 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Fin (p*R)))
    (s : Finset I) (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a ≤ 1)
    (tuple : I → Fin k → Fin (p*R)) (due : I → Fin k → ℕ)
    (t u : ℝ) (hu : |u| ≤ 1) :
    ‖timed p R (i-i/100) (i/100) l c a₀ U s w tuple due t u‖^400 ≤
      (100^i * Real.exp (2*|t|))^400 * (1 / (p : ℝ)^i) := by
  have he : i-i/100+i/100 = i := by omega
  have hinv : R^(i-i/100+i/100)*c ≡ 1 [MOD p^(i-i/100+i/100)] := by rwa [he]
  have h := schedule (l := l) hc hinv U s w hw hs tuple due t u hu
    (rate400 hp hp' ha ha' hc hR hl hl' hd hi)
  rwa [he] at h

omit [NeZero p] in
/-- Sufficient budget with an optional multiplicity L for equally bounded tests. -/
theorem budget {N i : ℕ} {L B : ℝ} {z : ℂ} (hp : 0 < p) (hL : 0 ≤ L)
    (hsize : (L*B)^(2000*N) ≤ ((p:ℝ)^i)^3)
    (h : ‖z‖^(400*N) ≤ B^(400*N) * (1 / (p : ℝ)^i)) :
    (L*‖z‖)^(1000*N) ≤ 1 / (p : ℝ)^i := by
  have hz : (L*‖z‖)^(400*N) ≤ (L*B)^(400*N) * (1 / (p : ℝ)^i) := by
    rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, show 1000*N*2 = 400*N*5 by omega, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hz 5).trans ?_
  rw [mul_pow, ← pow_mul, show 400*N*5 = 2000*N by omega]
  refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end Lumen.Bins
end
