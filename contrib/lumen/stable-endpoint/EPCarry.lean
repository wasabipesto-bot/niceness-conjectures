import BSRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

/-- Digit after k earlier fractional digits, using floors at terminations. -/
def letter (b k : ℕ) (x : ℝ) : ℤ :=
  ⌊(b:ℝ)^(k+1)*x⌋ - (b:ℤ)*⌊(b:ℝ)^k*x⌋

def agrees (b d : ℕ) (x y : ℝ) := ∀ k < d, letter b k x = letter b k y

theorem crossed (hb : 0 < b) (hk : k ≤ d) (hxy : x ≤ y)
    (hf : ⌊(b:ℝ)^k*x⌋ ≠ ⌊(b:ℝ)^k*y⌋) :
    ∃ a : ℤ, (b:ℝ)^d*x < a ∧ (a:ℝ) ≤ (b:ℝ)^d*y := by
  have h := lt_of_le_of_ne (Int.floor_mono
    (mul_le_mul_of_nonneg_left hxy (show 0 ≤ (b:ℝ)^k by positivity))) hf
  let q := ⌊(b:ℝ)^k*x⌋ + 1
  have hl : (b:ℝ)^k*x < q := by simp [q]
  have hu : (q:ℝ) ≤ (b:ℝ)^k*y := by
    have hp : q ≤ ⌊(b:ℝ)^k*y⌋ := h
    exact (Int.cast_le.mpr hp).trans (Int.floor_le _)
  refine ⟨(b:ℤ)^(d-k)*q,?_⟩
  have e : (b:ℝ)^d = (b:ℝ)^(d-k)*(b:ℝ)^k := by rw [← pow_add,Nat.sub_add_cancel hk]
  push_cast
  rw [e,mul_assoc,mul_assoc]
  exact ⟨mul_lt_mul_of_pos_left hl (by positivity),mul_le_mul_of_nonneg_left hu (by positivity)⟩

theorem carry (hb : 0 < b) (hxy : x ≤ y) (h : ¬ agrees b d x y) :
    ∃ a : ℤ, (b:ℝ)^d*x < a ∧ (a:ℝ) ≤ (b:ℝ)^d*y := by
  by_contra hn
  have hf (j : ℕ) (hj : j ≤ d) : ⌊(b:ℝ)^j*x⌋ = ⌊(b:ℝ)^j*y⌋ :=
    by_contra fun he => hn (crossed hb hj hxy he)
  apply h
  intro j hj
  rw [letter,letter,hf j hj.le,hf (j+1) hj]

theorem to_strip {B : ℕ} {a : ℤ} (hB : 0 < B) (hl : (B:ℝ)*x < a)
    (hu : (a:ℝ) ≤ B*y) (he : y-x ≤ δ) : closeTo B δ (Int.fract x) := by
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have h1 : x < (a:ℝ)/B := (lt_div_iff₀ hp).mpr (by rwa [mul_comm])
  have h2 : (a:ℝ)/B ≤ y := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  refine ⟨a-(B:ℤ)*⌊x⌋,?_⟩
  push_cast
  rw [Int.fract,sub_div,mul_div_cancel_left₀ _ hp.ne',
    sub_sub_sub_cancel_right,abs_of_neg (sub_neg.mpr h1)]
  linarith only [h2,he]

theorem failed_digit (hb : 0 < b) (hm : m ≤ d) (hxy : x ≤ y)
    (he : (b:ℝ)^(d-m)*(y-x) ≤ δ) (hn : ¬ agrees b d x y) :
    closeTo (b^m) δ (Int.fract ((b:ℝ)^(d-m)*x)) := by
  obtain ⟨a,hl,hu⟩ := carry hb hxy hn
  rw [mul_sub] at he
  refine to_strip (a:=a) (by positivity) ?_ ?_ he
  · rwa [Nat.cast_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  · rwa [Nat.cast_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le hm]

end Lumen.Endpoint
end
