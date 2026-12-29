import EventLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

theorem bin_card (d : Path p R) (j : ℕ) (c : Fin R) :
    #(binDigits p R (alphabet d j) c.val) = #(spare d j c) := by
  have e : binDigits p R (alphabet d j) c.val = (spare d j c).image Fin.val := by
    ext a
    simp only [binDigits,alphabet,spare,binSet,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,_,e⟩
      exact ⟨x,⟨Fin.ext e,h⟩,rfl⟩
    · rintro ⟨x,⟨e,h⟩,rfl⟩
      exact ⟨⟨x,h,rfl⟩,x.isLt,congrArg Fin.val e⟩
  rw [e,card_image_of_injective _ Fin.val_injective]

theorem bin_limits {d : Path p R} (h : Lumen.Fine.Balanced d j t u D) :
    ∃ L U : ℕ, Bins p R (alphabet d j) L U ∧ U ≤ p ∧
      |(L:ℝ)/p-u| ≤ D ∧ |(U:ℝ)/p-u| ≤ D := by
  let f := fun c : Fin R => #(spare d j c)
  obtain ⟨s,_,hl⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨a,_,hu⟩ := exists_max_image univ f univ_nonempty
  have size (c : Fin R) : f c ≤ p :=
    (card_le_card (filter_subset _ _)).trans_eq (size_bin c)
  refine ⟨f s,f a,⟨size s,?_⟩,size a,h.bins s,h.bins a⟩
  intro v hv
  rw [bin_card d j (⟨v,hv⟩ : Fin R)]
  exact ⟨hl _ (mem_univ _),hu _ (mem_univ _)⟩

theorem prod_error {a b x y e f : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hx : |a-x| ≤ e) (hb : |b-y| ≤ f) :
    |a*b-x*y| ≤ e+f := by
  calc
    _ ≤ |a*b-a*y| + |a*y-x*y| := abs_sub_le _ _ _
    _ = a*|b-y| + |a-x| * y := by
      rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hy]
    _ ≤ 1*f + e*1 := add_le_add (mul_le_mul ha' hb (abs_nonneg _) zero_le_one)
      (mul_le_mul hx hy' hy ((abs_nonneg _).trans hx))
    _ = _ := by ring

theorem interval {q a b x L U c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h₁ : |a-x| ≤ D) (h₂ : |b-x| ≤ D) (h₃ : |L-u| ≤ D) (h₄ : |U-u| ≤ D)
    (hc : 0 ≤ c) (hlo : a*b*L ≤ q+c) (hhi : q ≤ a*b*U) :
    |q-x*x*u| ≤ 3*D+c := by
  have h := prod_error ha ha' hx hx' h₁ h₂
  have hm := mul_nonneg ha hb
  have hm' : a*b ≤ 1 := (mul_le_mul ha' hb' hb zero_le_one).trans_eq (one_mul _)
  have hl := (abs_le.mp (prod_error hm hm' hu hu' h h₃)).1
  have hh := (abs_le.mp (prod_error hm hm' hu hu' h h₄)).2
  rw [abs_le]
  constructor <;> linarith

def scaled (p X Y H : ℕ) : ℝ := (H:ℝ) / (X*Y*p : ℝ)

omit [NeZero p] in
theorem divided {X Y a b H cost L U : ℕ} (hp : 0 < p) (hx : 0 < X) (hy : 0 < Y)
    (ha : a ≤ X) (hb : b ≤ Y) (hU : U ≤ p)
    (hl : a*b*L ≤ H + cost*X*Y) (hh : H ≤ a*b*U) :
    0 ≤ scaled p X Y H ∧ scaled p X Y H ≤ 1 ∧
    ((a:ℝ)/X)*((b:ℝ)/Y)*((L:ℝ)/p) ≤ scaled p X Y H + (cost:ℝ)/p ∧
    scaled p X Y H ≤ ((a:ℝ)/X)*((b:ℝ)/Y)*((U:ℝ)/p) := by
  unfold scaled
  have he : (0:ℝ) < X*Y*(p:ℝ) := by positivity
  have s : H ≤ X*Y*p := hh.trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hU)
  refine ⟨by positivity,(div_le_one he).mpr (by exact_mod_cast s),?_,?_⟩
  · rw [div_mul_div_comm,div_mul_div_comm]
    have eq : (cost:ℝ)/p = ((cost:ℝ)*X*Y)/(X*Y*p:ℝ) := by field_simp
    rw [eq, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) he.le
  · rw [div_mul_div_comm,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) he.le

end Lumen.Avoid
end
