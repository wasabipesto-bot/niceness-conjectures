import ScaleCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}
open Lumen.Narrow (words residue Windows)

def cost (n f : ℕ) := n*n+5*n*f+(2*n+1)

/-- The two length-n word test families at the starting alphabet. -/
def WordTests (p R n : ℕ) (S : Finset ℕ) (u D : ℝ) : Prop :=
  ∀ E, E = 1 ∨ E = R → ∀ C,
    let W := words p R n E C
    |(#(W.filter (good (p*R) n S)) : ℝ) / #W - u^n| ≤ D

theorem prefix_bound {d : Path p R} (hc : p.Coprime R) (A B : ℕ)
    (hw : Windows p R n l k) (h : Lumen.Fine.Balanced d j t u D)
    (ht : WordTests p R n (alphabet d j) u D) (z : Letter p R) {F : Finset ℕ}
    (hz : fresh d j z) (hf : z.val ∈ F) :
    let S := alphabet d j
    let X := words p R n R (residue p R n A z.val)
    let Y := words p R n 1 B
    let q := scaled p #X #Y #(pairs p R n A B z.val S F)
    0 ≤ q ∧ q ≤ 1 ∧ |q-u^(2*n+1)| ≤ 3*D + (cost n #F:ℝ)/p := by
  intro S X Y q
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have hx : 0 < #X := card_pos.mpr (Lumen.Narrow.nonempty_narrow _ hr hw)
  have hy : 0 < #Y := by
    unfold Y
    rw [Lumen.Narrow.ordinary _ _ _ _ hr]
    positivity
  obtain ⟨L,U,hb,hU,hL',hU'⟩ := bin_limits h
  obtain ⟨lo,hi⟩ := full_hit A B hp hr hc.symm hw hb z.isLt ((mem_alphabet ..).mpr hz) hf
  let P := good (p*R) n S
  have ax := card_le_card (filter_subset P X)
  have ay := card_le_card (filter_subset P Y)
  obtain ⟨hq,hq',lower,upper⟩ := divided hp hx hy ax ay hU lo hi
  refine ⟨hq,hq',?_⟩
  have u0 : 0 ≤ u := by linarith [h.lo]
  have he : u^(2*n+1) = u^n*u^n*u := by rw [pow_succ,two_mul,pow_add]
  rw [he]
  exact interval (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ax))
    (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ay))
    (pow_nonneg u0 _) (pow_le_one₀ u0 h.hi) u0 h.hi
    (ht R (.inr rfl) (residue p R n A z.val)) (ht 1 (.inl rfl) B)
    hL' hU' (by positivity) lower upper

omit [NeZero p] [NeZero R] in
theorem width (hr : 0 < R) (hw : Windows p R n l k) : R ≤ p^n := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < R^n)
  have e := hw.enough
  rw [mul_pow,mul_comm (R^n) R] at e
  omega

theorem rounded (hw : Windows p R n l k) (C : ℕ) :
    let V := (R:ℝ)*#(words p R n R C)/(p:ℝ)^n
    |V-1| ≤ (R:ℝ)/p^n ∧ V ≤ 2 := by
  intro V
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have hpos : 0 < (p:ℝ)^n := by positivity
  obtain ⟨hl,hu⟩ := Lumen.Narrow.counts p R n R C hr hr
  have low : (p:ℝ)^n < ((#(words p R n R C):ℝ)+1)*R := by exact_mod_cast hu
  have high : (#(words p R n R C):ℝ)*R < (p:ℝ)^n + R := by exact_mod_cast hl
  have size : (R:ℝ) ≤ (p:ℝ)^n := by exact_mod_cast width hr hw
  unfold V
  have e : (R:ℝ)*#(words p R n R C)/(p:ℝ)^n - 1 =
      ((R:ℝ)*#(words p R n R C) - (p:ℝ)^n)/(p:ℝ)^n := by
    rw [sub_div, div_self hpos.ne']
  rw [e,abs_div,abs_of_pos hpos]
  constructor
  · apply div_le_div_of_nonneg_right _ hpos.le
    rw [abs_le]
    constructor <;> linarith
  · rw [div_le_iff₀ hpos]
    linarith

theorem scale_identity (A B z n : ℕ) (S F : Finset ℕ) (hw : Windows p R n l k) :
    let X := words p R n R (residue p R n A z)
    let Y := words p R n 1 B
    (p:ℝ)*R*refMass p R n z S F (A,B) =
      ((R:ℝ)*#X/(p:ℝ)^n)*scaled p #X #Y #(pairs p R n A B z S F) := by
  intro X Y
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have hx : 0 < #X := card_pos.mpr (Lumen.Narrow.nonempty_narrow _ hr hw)
  have hy : #Y = p^n := Lumen.Narrow.ordinary _ _ _ _ hr
  dsimp only [refMass,scaled]
  rw [hy,Nat.cast_pow,pow_succ]
  field_simp

theorem reference {d : Path p R} (hc : p.Coprime R) (ab : ℕ × ℕ)
    (hw : Windows p R n l k) (h : Lumen.Fine.Balanced d j t u D)
    (ht : WordTests p R n (alphabet d j) u D) (z : Letter p R) {F : Finset ℕ}
    (hz : fresh d j z) (hf : z.val ∈ F) :
    let M := refMass p R n z.val (alphabet d j) F ab
    (p:ℝ)*R*M ≤ 2 ∧
    |(p:ℝ)*R*M-u^(2*n+1)| ≤ (R:ℝ)/p^n + (3*D + (cost n #F:ℝ)/p) := by
  rcases ab with ⟨A,B⟩
  dsimp only
  have e := scale_identity A B z.val n (alphabet d j) F hw
  dsimp only at e
  rw [e]
  obtain ⟨nq,sq,eq⟩ := prefix_bound hc A B hw h ht z hz hf
  obtain ⟨er,sr⟩ := rounded hw (residue p R n A z.val)
  refine ⟨(mul_le_mul sr sq nq (by norm_num)).trans_eq (mul_one _),?_⟩
  apply (abs_sub_le _ _ _).trans
  apply add_le_add _ eq
  rw [← sub_one_mul,abs_mul,abs_of_nonneg nq]
  exact (mul_le_mul er sq nq ((abs_nonneg _).trans er)).trans_eq (mul_one _)

end Lumen.Avoid
end
