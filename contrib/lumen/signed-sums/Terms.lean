import Centers

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

variable {p R i l m s n A N : ℕ}

/-- Arity and support size can vary from test to test. -/
structure Test (p R : ℕ) where
  arity : ℕ
  atoms : ℕ
  w : Fin atoms → ℝ
  pos : ∀ a, 0 ≤ w a
  sub : ∑ a, w a ≤ 1
  digits : Fin atoms → Fin arity → Fin (p*R)
  due : Fin arity → ℕ
  weightedCenter : Bool

def center (i : ℕ) (z : Test p R) :=
  if z.weightedCenter then
    (∑ a, z.w a) * ∏ q, density (p*R) (min i (z.due q))
  else density (p*R) i ^ z.arity

theorem center_ok (hi : 2*i ≤ p*R) (z : Test p R) : |center i z| ≤ 1 := by
  unfold center
  split
  · exact centered hi (sum_nonneg fun a _ => z.pos a) z.sub _
  · exact ordinary hi _

def sign (t : ℝ) (v : Bool) := if v then t else -t

/-- The support, center and deadlines are independent of the sign. -/
abbrev Tests (p R n s : ℕ) :=
  ((Fin R × Fin (s+1)) ⊕ Fin (R^n) ⊕ Fin (R^(n+1)) ⊕ Fin ((p*R)^40)) → Test p R

variable [NeZero p] [NeZero R]

def term (i m l c a₀ : ℕ) (t : ℝ) (Z : Tests p R n s) (x : Slot p R n s) :=
  let z := Z x.2
  timed p R (i-m) m l c a₀ ∅ univ z.w z.digits (fun _ => z.due) (sign t x.1) (center i z)

theorem add_errors {c a₀ : ℕ} {t : ℝ} (hp : 5 ≤ p)
    (hs : s ≤ p*R) (hR : R ≤ p^A) (hd : Depth p i) (h : Ready p N ((A+1)*(n+46)))
    (ht : |t| ≤ Real.exp (26 * Real.log p / 100)) (Z : Tests p R n s)
    (he : ∀ x, ‖term i m l c a₀ t Z x‖^(400*N) ≤
      (100^i * Real.exp (2*|sign t x.1|))^(400*N) * (1 / (p:ℝ)^i)) :
    (∑ x, ‖term i m l c a₀ t Z x‖)^(1000*N) ≤ 1 / (p:ℝ)^i := by
  have hr := NeZero.pos R
  have h1 : 1 ≤ p := by omega
  have hx : 46 ≤ (A+1)*(n+46) := by nlinarith
  have : Nonempty (Slot p R n s) := ⟨(true, Sum.inl (⟨0,hr⟩, ⟨0, by omega⟩))⟩
  refine total _ h1 hx h hd (slots hp hr hs hR) ?_
  intro x
  refine ⟨sign t x.1, ?_, he x⟩
  have := control hd h1 ht
  unfold sign
  split <;> simpa only [abs_neg]

end Lumen.Family
end
