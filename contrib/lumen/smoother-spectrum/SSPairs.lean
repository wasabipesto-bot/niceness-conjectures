import PSGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Spectrum
open Finset Real Lumen.Fejer Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {q D : ℕ} {n : ℤ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

def line (D : ℕ) := Icc (-(D:ℤ)) (D:ℤ)

def delta (p : ℕ × ℕ) : ℤ := (p.1:ℤ)-p.2

theorem box_eq (D : ℕ) : box (D+1) = line D ×ˢ line D := by
  simp [box,line]

theorem delta_mem (D : ℕ) (p : ℕ × ℕ) (hp : p ∈ nodes D) : delta p ∈ line D := by
  simp only [nodes,mem_product,mem_range] at hp
  rw [line,mem_Icc,delta]
  omega

theorem multiplicity (D : ℕ) (n : ℤ) :
    #((nodes D).filter fun p => delta p = n) = D - n.natAbs := by
  rw [← card_range (D - n.natAbs)]
  refine card_bij (fun p _ => min p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter,nodes,mem_product,mem_range,mem_range,delta] at hp
    rw [mem_range]
    omega
  · intro p hp r hr he
    rw [mem_filter,nodes,mem_product,mem_range,mem_range,delta] at hp hr
    apply Prod.ext <;> omega
  · intro a ha
    rw [mem_range] at ha
    refine ⟨(a+n.toNat,a+(-n).toNat),?_,?_⟩
    · rw [mem_filter,nodes,mem_product,mem_range,mem_range,delta]
      omega
    · dsimp only
      omega

def tent (D : ℕ) (n : ℤ) : ℝ := ((D - n.natAbs : ℕ):ℝ) / D

theorem tent_bounds (D : ℕ) (n : ℤ) : 0 ≤ tent D n ∧ tent D n ≤ 1 := by
  unfold tent
  exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)⟩

theorem tent_dc (hd : 0 < D) : tent D 0 = 1 := by
  simp [tent,hd.ne']

theorem tent_end (he : D ≤ n.natAbs) : tent D n = 0 := by
  simp [tent,Nat.sub_eq_zero_of_le he]

end Lumen.Spectrum
end
