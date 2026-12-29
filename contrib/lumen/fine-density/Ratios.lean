import BinRoom

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fine
open Lumen.Bins (offset available)
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n j t i : ℕ} [NeZero p] [NeZero R]
variable {d : Path p R} {u D : ℝ}

def err (i : ℕ) (a : ℝ) := 4*((3/2:ℝ)^i - 1)*a

theorem err_succ (i : ℕ) (a : ℝ) :
    err (i+1) a = err i a * (3/2) + 2*a := by
  unfold err
  rw [pow_succ]
  ring

theorem small (h : Balanced d j t u D) : D + (t:ℝ)/p ≤ 1/4 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hb : (20:ℝ)*t ≤ 3*p := by exact_mod_cast h.budget
  have ht : (t:ℝ)/p ≤ 3/20 := (div_le_iff₀ hp).mpr (by linarith)
  linarith [h.error]

theorem scaled_rate (h : Balanced d j t u D) (hi : i ≤ t) (hf : fresh d (j+i) (d (j+i))) :
    |u * rate d (j+i) (d (j+i)) - 1| ≤ 2*(D + (t:ℝ)/p) := by
  let c := offset p R (d (j+i))
  let a : ℝ := (quota d (j+i) c : ℝ)/p
  obtain ⟨ha,hb⟩ := fraction h hi c
  change 1/2 ≤ a at ha
  change |a-u| ≤ _ at hb
  have pos : 0 < a := by linarith
  have he : u * rate d (j+i) (d (j+i)) = u/a := by
    unfold a quota c
    simp only [rate,hf,ite_true,div_div_eq_mul_div,mul_div_assoc]
  rw [he,show u/a-1 = (u-a)/a by rw [sub_div,div_self pos.ne'],abs_div,
    abs_of_pos pos,abs_sub_comm,div_le_iff₀ pos]
  have h₀ := error_nonneg h
  exact hb.trans (by nlinarith [show 0 ≤ (t:ℝ)/p by positivity])

theorem telescope {x y a : ℝ} (hx : |x-1| ≤ err i a) (hy : |y-1| ≤ 2*a)
    (ha : a ≤ 1/4) : |x*y-1| ≤ err (i+1) a := by
  have hb : |y| ≤ 3/2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    rw [abs_le]
    constructor <;> linarith
  calc
    |x*y-1| ≤ |x*y-y| + |y-1| := abs_sub_le _ _ _
    _ = |x-1| * |y| + |y-1| := by rw [show x*y-y = (x-1)*y by ring,abs_mul]
    _ ≤ err i a * (3/2) + 2*a :=
      add_le_add (mul_le_mul hx hb (abs_nonneg y) ((abs_nonneg _).trans hx)) hy
    _ = err (i+1) a := (err_succ ..).symm

/-- Work with the same raw product as the endpoint likelihood. -/
theorem on_legal (h : Balanced d j t u D) (hi : i ≤ t) (hl : legal d (j+i)) :
    |u^i * (∏ a ∈ range i, rate d (j+a) (d (j+a))) - 1| ≤ err i (D+(t:ℝ)/p) := by
  induction i with
  | zero => simp [err]
  | succ i ih =>
    rw [Nat.add_succ,legal_succ] at hl
    rw [prod_range_succ,pow_succ,mul_mul_mul_comm]
    exact telescope (ih (by omega) hl.1) (scaled_rate h (by omega) hl.2) (small h)

theorem off_legal (h : Balanced d j t u D) (hl : ¬legal d (j+i)) :
    (∏ a ∈ range i, rate d (j+a) (d (j+a))) = 0 := by
  unfold legal at hl
  push Not at hl
  obtain ⟨a,ha,hbad⟩ := hl
  have hja : j ≤ a := by
    by_contra! e
    exact hbad (h.start a e)
  apply prod_eq_zero (mem_range.mpr (show a-j < i by omega))
  rw [Nat.add_sub_of_le hja]
  simp [rate,hbad]

theorem relative (h : Balanced d j t u D) (hi : i ≤ t) :
    let I : ℝ := if legal d (j+i) then 1 else 0
    |u^i * (∏ a ∈ range i, rate d (j+a) (d (j+a))) - I| ≤ err i (D+(t:ℝ)/p) * I := by
  dsimp only
  by_cases hl : legal d (j+i)
  · rw [ite_eq_left hl,mul_one]
    exact on_legal h hi hl
  · rw [ite_eq_right hl,off_legal h hl,mul_zero,mul_zero,sub_zero,abs_zero]

end Lumen.Fine
end
