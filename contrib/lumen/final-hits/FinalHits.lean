import ExactHit
import Comparison

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Hits
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]
open Lumen.Narrow (words ordinary)

theorem read_hit (v : DigitWord p R m) (k n : ℕ) (z : Letter p R) :
    hit n z (block v k (n+1)) = if digit v (k+n) = z then (1:ℝ) else 0 := by
  simp only [hit,last_digit,Fin.val_inj]

theorem unit_mean (n C : ℕ) :
    (𝔼 _ ∈ words p R n 1 C, (1:ℝ)) ≤ 1 := by
  have h : (words p R n 1 C).Nonempty := by
    rw [← card_pos,ordinary _ _ _ _ (NeZero.pos _)]
    exact Nat.pow_pos (NeZero.pos _)
  rw [expect_const h]

/-- The three probabilities in the normalized, continued law. The two
    specified letters may be equal, or may merely have equal offsets. -/
theorem final_hits (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
    (hk : k+(n+1) ≤ m) (hd : legal (path x w) (2*r+2*k))
    (hs : under (path x w) (2*r+2*k)) (hp : 3*(p/2+2*(n+1)) ≤ 2*p)
    (hw : R ≤ p^n) (z y : Letter p R) :
    let q := (2:ℝ) / ↑(p*R : ℕ)
    let C := (3:ℝ)^(2*(n+1))
    run x (fun _ => 1) (n+1) k w = 1 ∧
    (run x (fun v => if digit v.1 (k+n) = z then 1 else 0) (n+1) k w).re ≤ C*q ∧
    (run x (fun v => if digit v.2 (k+n) = y then 1 else 0) (n+1) k w).re ≤ C*q ∧
    (run x (fun v => if digit v.1 (k+n) = z ∧ digit v.2 (k+n) = y then 1 else 0)
      (n+1) k w).re ≤ C*(q*q) := by
  refine ⟨total x w hk hd hs hp hc, ?_, ?_, ?_⟩
  · simpa only [read_hit,mul_one,apply_ite Complex.ofReal,Complex.ofReal_one,
      Complex.ofReal_zero] using
      product_bound x w hk hd hs hp hc (hit n z) (fun _ => 1) (hit_nonneg n z)
        (fun _ => zero_le_one) (hit_bound _ z hw) (unit_mean _ _)
  · simpa only [read_hit,one_mul,apply_ite Complex.ofReal,Complex.ofReal_one,
      Complex.ofReal_zero] using
      product_bound x w hk hd hs hp hc (fun _ => 1) (hit n y)
        (fun _ => zero_le_one) (hit_nonneg n y) (unit_mean _ _) (hit_bound _ y hw)
  · simpa only [read_hit,ite_mul,one_mul,zero_mul,← ite_and,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero] using
      product_bound x w hk hd hs hp hc (hit n z) (hit n y) (hit_nonneg n z)
        (hit_nonneg n y) (hit_bound _ z hw) (hit_bound _ y hw)

end Lumen.Hits
end
