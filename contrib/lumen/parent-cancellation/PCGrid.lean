import SSBounds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

abbrev Idx := ℕ × ℕ

def combine (L : ℕ) (u j : Idx) : Idx := (j.1+L*u.1, j.2+L*u.2)

theorem group (P L : ℕ) (hL : 0 < L) {A : Type*} [AddCommMonoid A] (g : Idx → A) :
    (∑ v ∈ nodes (P*L), g v) =
      ∑ u ∈ nodes P, ∑ j ∈ nodes L, g (combine L u j) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => combine L p.1 p.2)
    (fun v _ => ((v.1/L,v.2/L),(v.1%L,v.2%L))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ h
    simp only [mem_product,nodes,mem_range] at h
    have aux (a x : ℕ) (ha : a < P) (hx : x < L) : x + L*a < P*L := by
      have hh := Nat.mul_le_mul_right L ha
      rw [Nat.succ_mul,mul_comm a] at hh
      omega
    exact mem_product.mpr ⟨mem_range.mpr (aux a x h.1.1 h.2.1),
      mem_range.mpr (aux b y h.1.2 h.2.2)⟩
  · intro v h
    simp only [nodes,mem_product,mem_range] at h ⊢
    exact ⟨⟨(Nat.div_lt_iff_lt_mul hL).mpr h.1,(Nat.div_lt_iff_lt_mul hL).mpr h.2⟩,
      Nat.mod_lt _ hL,Nat.mod_lt _ hL⟩
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ h
    simp only [nodes,mem_product,mem_range] at h
    simp [combine,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt h.2.1,
      Nat.div_eq_of_lt h.2.2,Nat.mod_eq_of_lt h.2.1,Nat.mod_eq_of_lt h.2.2]
  · intro v _
    simp [combine,Nat.mod_add_div]

theorem split_point (hP : 0 < P) (hL : 0 < L) (u j : Idx) :
    point (P*L) (combine L u j) = point P u + point (P*L) j := by
  ext <;> simp only [point,combine,Prod.fst_add,Prod.snd_add] <;>
    push_cast <;> field_simp <;> ring

def Centered (P L : ℕ) (f : ℝ × ℝ → ℂ) :=
  ∀ u ∈ nodes P, ∑ j ∈ nodes L, f (point (P*L) (combine L u j)) = 0

theorem size (P : ℕ) : (#(nodes P):ℝ) = (P:ℝ)^2 := by
  simp [nodes,card_product,sq]

end Lumen.Parent
end
