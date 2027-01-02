import SGStart

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}

structure Node where
  P : ℕ
  Q : ℕ
  w : Span
  H : Finset ℕ

structure Live (q : ℝ) (B j : ℕ) (x : Node) : Prop where
  guard : Guard q B x.P x.Q
  shape : Portion q B x.P x.Q x.w
  size : #x.H = 2*j

structure Family (q : ℝ) (B j : ℕ) (X : Finset Node) : Prop where
  live : ∀ x ∈ X, Live q B j x
  fast : Set.InjOn Node.P ↑X
  slow : Set.InjOn Node.Q ↑X

def sons (q : ℝ) (B b : ℕ) (D : Finset ℕ) (x : Node) :=
  children q B b x.P x.Q x.w D x.H

def nextNode (q : ℝ) (B b : ℕ) (x : Node) (i : ℕ) : Node :=
  let s := label q B b x.P x.Q i
  ⟨b*x.P+i,b*x.Q+s,fast q B b x.P i,insert i (insert s x.H)⟩

def Edge (q : ℝ) (B b : ℕ) (D : Finset ℕ) (x : Node) (i : ℕ) :=
  Descendant q B b x.P x.Q x.w D x.H i

structure Ready (q : ℝ) (B b : ℕ) (D : Finset ℕ) (x : Node) : Prop where
  count : (b:ℝ)/200 ≤ (#(sons q B b D x):ℝ)
  actual : ∀ i ∈ sons q B b D x, Edge q B b D x i

def originRow (B : ℕ) := (B+7)/8

theorem row_bounds (hB : 10 ≤ B) : (B:ℝ)/8 ≤ originRow B ∧ (originRow B:ℝ)+1 ≤ B := by
  have h1 : B ≤ 8*originRow B := by unfold originRow; omega
  have h2 : originRow B + 1 ≤ B := by unfold originRow; omega
  have ht : (B:ℝ) ≤ 8*originRow B := by exact_mod_cast h1
  exact ⟨by linarith only [ht],by exact_mod_cast h2⟩

theorem row_offset (h : InRange B i) :
    originRow B + (i-originRow B) = i ∧ i-originRow B ∈ range (B-originRow B) := by
  have h1 : B ≤ 8*i := by
    have h1' : (B:ℝ) ≤ 8*i := by linarith only [h.low]
    exact_mod_cast h1'
  have h2 : i+1 ≤ B := by exact_mod_cast h.high
  rw [mem_range]
  unfold originRow
  omega

end Lumen.ParentCount
end
