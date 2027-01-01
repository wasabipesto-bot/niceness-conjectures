import GDInterval

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

open Lumen.CleanStep Lumen.DigitCenter

def index (b T : ℕ) (t : ℝ) := (full b T t).1 + (full b T t).2

def clean (b T : ℕ) (Z : Finset ℕ) : Set ℝ := {t | t ∈ band ∧ event b T Z t}

def piece (b T : ℕ) (Z : Finset ℕ) (k : ℕ) : Set ℝ :=
  {t | t ∈ clean b T Z ∧ index b T t = k}

theorem in_band (ht : t ∈ band) : 0 ≤ t ∧ t < 1 :=
  ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/2) ht.1,ht.2.trans (by norm_num)⟩

theorem index_lt (hb : 0 < b) (T : ℕ) (ht : t ∈ band) : index b T t < 2*b^T-1 := by
  obtain ⟨h0,h1⟩ := in_band ht
  have he : full b T t ∈ Lumen.PolyTest.nodes (b^T) :=
    address_mem (by positivity)
      ⟨⟨sq_nonneg _,pow_lt_one₀ h0 h1 (by decide)⟩,
       ⟨pow_nonneg h0 _,pow_lt_one₀ h0 h1 (by decide)⟩⟩
  have hx := mem_range.mp (mem_product.mp he).1
  have hy := mem_range.mp (mem_product.mp he).2
  unfold index
  omega

theorem ordered (b T : ℕ) {x y : ℝ} (hx : x ∈ band) (hxy : x ≤ y) :
    (full b T x).1 ≤ (full b T y).1 ∧ (full b T x).2 ≤ (full b T y).2 := by
  have ha (k : ℕ) : ⌊((b^T:ℕ):ℝ)*x^k⌋.toNat ≤ ⌊((b^T:ℕ):ℝ)*y^k⌋.toNat :=
    Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (in_band hx).1 hxy _) (by positivity)))
  exact ⟨ha 2,ha 3⟩

theorem connected (hb : 0 < b) (T : ℕ) (Z : Finset ℕ) (k : ℕ) :
    (piece b T Z k).OrdConnected := by
  let : NeZero b := ⟨hb.ne'⟩
  constructor
  intro x hx y hy t ht
  have hband : t ∈ band := ⟨hx.1.1.1.trans ht.1,ht.2.trans_lt hy.1.1.2⟩
  obtain ⟨h1,h2⟩ := ordered b T hx.1.1 ht.1
  obtain ⟨h3,h4⟩ := ordered b T hband ht.2
  have he := hx.2.trans hy.2.symm
  unfold index at he
  have hv : full b T t = full b T x := Prod.ext (by omega) (by omega)
  refine ⟨⟨hband,?_⟩,?_⟩
  · rw [event_iff (in_band hband).1,hv]
    exact (event_iff (in_band hx.1.1).1).mp hx.1.2
  · rw [index,hv]
    exact hx.2

end Lumen.GridStart
end
