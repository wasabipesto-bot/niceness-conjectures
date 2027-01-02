import PCPullback

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}
variable {X Y : Finset Node} {x y : Node}

def pairs (q : ℝ) (B b : ℕ) (D : Finset ℕ) (X : Finset Node) : Finset (Σ _ : Node, ℕ) :=
  (selected q B b D X).sigma (fun x => sons q B b D x)

def update (q : ℝ) (B b : ℕ) (z : Σ _ : Node, ℕ) := nextNode q B b z.1 z.2

def advance (q : ℝ) (B b : ℕ) (D : Finset ℕ) (X : Finset Node) :=
  (pairs q B b D X).image (update q B b)

theorem member (hz : (⟨x,i⟩ : Σ _ : Node, ℕ) ∈ pairs q B b D X) :
    x ∈ X ∧ i ∈ sons q B b D x ∧ Edge q B b D x i := by
  obtain ⟨hx,hi⟩ := mem_sigma.mp hz
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  exact ⟨hm,hi,hr.actual i hi⟩

theorem same_slow (hq : power q) (h : Budget T b B j D) (a : Live q B j x)
    (hi : i ∈ sons q B b D x) (hk : k ∈ sons q B b D x)
    (he : label q B b x.P x.Q i = label q B b x.P x.Q k) : i = k := by
  have hb : 10000 ≤ b := by have := h.history; omega
  have hB : (b:ℝ) ≤ B := by exact_mod_cast h.scale
  have hp : Row q x.P B b :=
    ⟨hq,by omega,hB,a.guard.fast.low,a.guard.fast.high⟩
  have hm : 10000 ≤ (b:ℝ)*B := by
    have hb' : (10000:ℝ) ≤ b := by exact_mod_cast hb
    exact hb'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have c := Lumen.LongPortions.cover a.shape hp hm (trim a.shape (by omega))
  exact Lumen.ChildMatch.injective c D (mem_filter.mp (mem_filter.mp hi).1).1
    (mem_filter.mp (mem_filter.mp hk).1).1 he

theorem fst_inj (a : Family q B j X) :
    Set.InjOn (fun z => (update q B b z).P) ↑(pairs q B b D X) := by
  rintro ⟨x,i⟩ hi ⟨y,k⟩ hk he
  obtain ⟨hx,_,hc⟩ := member hi
  obtain ⟨hy,_,hd⟩ := member hk
  obtain ⟨h1,h2⟩ := radix (P:=x.P) (Q:=y.P) hc.first hd.first he
  have hxy := a.fast hx hy h1
  subst y k
  rfl

theorem snd_inj (hq : power q) (h : Budget T b B j D) (a : Family q B j X) :
    Set.InjOn (fun z => (update q B b z).Q) ↑(pairs q B b D X) := by
  rintro ⟨x,i⟩ hi ⟨y,k⟩ hk he
  obtain ⟨hx,hi',hc⟩ := member hi
  obtain ⟨hy,hk',hd⟩ := member hk
  obtain ⟨h1,h2⟩ := radix (P:=x.Q) (Q:=y.Q) hc.second hd.second he
  have hxy := a.slow hx hy h1
  subst y
  have hik := same_slow hq h (a.live _ hx) hi' hk' h2
  subst k
  rfl

end Lumen.ParentCount
end
