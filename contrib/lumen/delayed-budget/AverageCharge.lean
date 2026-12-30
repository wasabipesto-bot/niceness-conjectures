import SignedCharge

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable {C : ℝ} {c : ℕ}

theorem nu_le {f g : Path p R → ℝ} (h : ∀ x, f x ≤ g x) :
    nu p R j c a₀ f ≤ nu p R j c a₀ g :=
  expect_le_expect fun _ _ => mul_le_mul_of_nonneg_left (h _) (Adjacent.nonneg _ _)

theorem nu_nonneg {f : Path p R → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ nu p R j c a₀ f := by
  have he := nu_le (p:=p) (R:=R) (j:=j) (c:=c) (a₀:=a₀) (f:=fun _ => 0) h
  simpa [nu] using he

theorem linear {f g h : Path p R → ℝ} {a b : ℝ}
    (he : ∀ x, a*f x ≤ b*g x + (g x - h x)) :
    a*nu p R j c a₀ f ≤ b*nu p R j c a₀ g + (nu p R j c a₀ g - nu p R j c a₀ h) := by
  unfold nu
  rw [mul_expect,mul_expect,← expect_sub_distrib,← expect_add_distrib]
  apply expect_le_expect
  intro k _
  let x := Adjacent.rootPath p R j 0 c (a₀+p*k.val)
  have hh := mul_le_mul_of_nonneg_left (he x) (Adjacent.nonneg x (2*j))
  convert hh using 1 <;> dsimp only [x] <;> ring

variable (Z : Tests p R n s) (j : ℕ)

theorem point (x : Path p R) (ht : 0 ≤ t) (htu : t ≤ u) (hq : 0 ≤ q) (hC : C ≤ q) :
    C * integrand Z j t x ≤ q*(logSlots p R n s+2) * potential Z j ((1+q)*u) x +
      (potential Z j ((1+q)*u) x - potential Z j u x) := by
  have hu := ht.trans htu
  have hd := nonneg Z j x
  have hv := pos Z j x t
  have h₁ : C * integrand Z j t x ≤ q * ((1 + u * discrepancy Z j x) * potential Z j u x) := by
    unfold integrand
    rw [abs_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_right hC (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ hq)
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right htu hd))
      (monotone Z j x ht htu) hv (by positivity)
  have h₂ := monotone Z j x hu (show u ≤ (1+q)*u by nlinarith)
  have hl := log_nonneg p R n s
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ q*(logSlots p R n s+2))
  linarith only [h₁,h₃,seven Z j x u hq]

theorem average (c a₀ : ℕ) (ht : 0 ≤ t) (htu : t ≤ u) (hq : 0 ≤ q) (hC : C ≤ q) :
    C * nu p R j c a₀ (integrand Z j t) ≤
      q*(logSlots p R n s+2) * nu p R j c a₀ (potential Z j ((1+q)*u)) +
      (nu p R j c a₀ (potential Z j ((1+q)*u)) - nu p R j c a₀ (potential Z j u)) :=
  linear (fun x => point Z j x ht htu hq hC)

end Lumen.Delayed
end
