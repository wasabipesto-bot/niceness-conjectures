import GRTranslate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint Lumen.Full Lumen.Cube Lumen.NearVertex
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

def density (b p s : ℕ) : ℝ := (b:ℝ)^s / stride b p s

def wide (N ξ : ℝ) := Finset.Ico ⌈N/2-ξ⌉ ⌈199*N/200-ξ⌉

def good (b s : ℕ) (Z : Finset ℕ) (N ξ : ℝ) :=
  (wide N ξ).filter fun j => event b s Z (sample ξ N j)

def lowerCount (b s L : ℕ) (N : ℝ) :=
  ∀ Z ⊆ range b, 7*s ≤ #Z → ∀ ξ : ℝ, 0 ≤ ξ → ξ < 1 → L ≤ #(good b s Z N ξ)

theorem mem_wide (hn : 0 < N) {i : ℤ} :
    i ∈ wide N ξ ↔ 1/2 ≤ sample ξ N i ∧ sample ξ N i < 199/200 := by
  rw [wide,mem_Ico,Int.ceil_le,Int.lt_ceil,sample,le_div_iff₀ hn,div_lt_iff₀ hn]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem nonneg (hn : 0 < N) (hξ : ξ < 1) {i : ℤ} (hi : i ∈ wide N ξ) : 0 ≤ i := by
  have hl := ((mem_wide hn).mp hi).1
  rw [sample,le_div_iff₀ hn] at hl
  have h : (-1:ℝ) < i := by linarith
  have : -(1:ℤ) < i := by exact_mod_cast h
  omega

def liftRow (a D : ℕ) (i : ℤ) := a + D*i.toNat

theorem lift_inj (hn : 0 < N) (hξ : ξ < 1) {a D : ℕ} (hd : 0 < D) :
    Set.InjOn (liftRow a D) (↑(wide N ξ) : Set ℤ) := by
  intro i hi j hj hij
  have h := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  have h1 := nonneg hn hξ hi
  have h2 := nonneg hn hξ hj
  omega

theorem lift_eq (hb : 1 < b) (hp : 0 < p) {a : ℕ} {i : ℤ} (hi : 0 ≤ i) :
    sample ((a:ℝ)/stride b p s) (density b p s) i =
      (liftRow a (stride b p s) i:ℝ)/b^s := by
  have hd : 0 < (stride b p s:ℝ) := by exact_mod_cast stride_pos hb hp s
  rw [sample,density,liftRow,Nat.cast_add,Nat.cast_mul,show (i.toNat:ℝ) = i by rw [← Int.cast_natCast,Int.toNat_of_nonneg hi]]
  field_simp
  ring

theorem bounds (hb : 1 < b) (h1 : 1/2 ≤ (x:ℝ)/b^s) (h2 : (x:ℝ)/b^s < 199/200) :
    b^s ≤ 2*x ∧ x < b^s := by
  have hp : 0 < (b:ℝ)^s := by positivity
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  constructor
  · exact_mod_cast (by linarith : (b:ℝ)^s ≤ 2*x)
  · exact_mod_cast (by linarith : (x:ℝ) < b^s)

end Lumen.GridRows
end
