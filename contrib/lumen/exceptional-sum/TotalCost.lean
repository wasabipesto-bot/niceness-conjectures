import ExponentialCost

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

theorem startup {a : ℕ} (hp : 5 ≤ p) (hr : R ≤ p^a) (hs : 8*s ≤ p*R)
    (hl : 10000 ≤ log p) (hb : (↑((a+1)*(n+46)):ℝ) ≤ log p)
    (hu : U ≤ (p:ℝ)*Fintype.card (Slot p R n s)) :
    ((n:ℝ)+1)*U+1 ≤ exp ((log p)^3) := by
  let T : ℝ := Fintype.card (Slot p R n s)
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (Fintype.card_pos (α:=Slot p R n s) : 1 ≤ _)
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 ≤ log p := by linarith
  have hn : (n:ℝ)+1 ≤ log p :=
    le_trans (by exact_mod_cast (show n+1 ≤ (a+1)*(n+46) by nlinarith)) hb
  have hn' := hn.trans (Real.log_le_sub_one_of_pos h₀)
  have hx : ((n:ℝ)+1)*U+1 ≤ (p:ℝ)^2*T := by
    have he := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)+1)
    change ((n:ℝ)+1)*U ≤ ((n:ℝ)+1)*(p*T) at he
    have ht : 1 ≤ (p:ℝ)*T := by nlinarith
    linarith only [he,ht,mul_le_mul_of_nonneg_right hn' (zero_le_one.trans ht)]
  have ht : log T ≤ (log p)^2 := by
    refine (Delayed.log_bound hp hr (by omega : s ≤ p*R) (n:=n)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right hb h₁
  have ht' := zero_lt_one.trans_le hT
  refine hx.trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) ht'.ne',Real.log_pow]
  push_cast
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg (log p))
  nlinarith

theorem cost {a H : ℕ} (hp : 5 ≤ p) (hr : R ≤ p^a) (hs : 8*s ≤ p*R)
    (hH : 1 ≤ H) (h : Ready p H ((a+1)*(n+46))) (hk : 0 ≤ K)
    (hk' : K ≤ log p / 100) (hu : U ≤ (p:ℝ)*Fintype.card (Slot p R n s)) :
    (↑(s-d):ℝ)*loss p R n s K U ≤ 1/(4*(p:ℝ)) := by
  have hp₀ := NeZero.pos p
  have hr₀ := NeZero.pos R
  obtain ⟨hl,hb⟩ := room hH h
  have hx := startup hp hr hs hl hb hu
  have hy := rate_cost hp hr hs hk hk' hl hb
  have hz := size_cost hr hl hb
  have ht := three hx hy (by positivity) hz hl
  have he := projection_cost (d:=d) hs
  unfold loss floorTemp
  linarith only [he,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (s-d)),
    show 1/(4*(p:ℝ)) = 2*(1/(8*(p:ℝ))) by ring]

end Lumen.Tail
end
