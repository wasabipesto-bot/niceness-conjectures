import FIMode
import VSCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ShellEnergy
open Finset Real Lumen.Intervals Lumen.NearVertex
open scoped BigOperators Classical
variable {K m : ℕ} {D Q R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

def height (p : ℤ × ℤ) := max |p.1| |p.2|

def box (K : ℕ) :=
  let b := Icc (-((K:ℤ)-1)) ((K:ℤ)-1)
  b ×ˢ b

def band (K : ℕ) := box (2*K) \ box K

theorem mem_box : p ∈ box K ↔ height p < (K:ℤ) := by
  simp only [box,mem_product,mem_Icc,height,max_lt_iff]
  rw [← abs_le,← abs_le]
  omega

theorem mem_band : p ∈ band K ↔ (K:ℤ) ≤ height p ∧ height p < 2*(K:ℤ) := by
  rw [band,mem_sdiff,mem_box,mem_box,not_lt,and_comm]
  push_cast
  rfl

theorem box_card (hK : 0 < K) : (#(box K):ℝ) = (2*(K:ℝ)-1)^2 := by
  unfold box
  dsimp only
  rw [card_product,Nat.cast_mul,Lumen.Shell.box_size (by omega : (0:ℤ) ≤ (K:ℤ)-1)]
  push_cast
  ring

theorem band_card (hK : 0 < K) : (#(band K):ℝ) = 12*(K:ℝ)^2 - 4*K := by
  have hs : box K ⊆ box (2*K) := by
    intro p hp
    rw [mem_box] at hp ⊢
    omega
  rw [band,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
    box_card (by omega),box_card hK]
  push_cast
  ring

theorem shell_cast : p ∈ band K ↔ Intervals.Shell K p.1 p.2 := by
  rw [mem_band,height,Intervals.Shell]
  have h : (↑(max |p.1| |p.2|) : ℝ) = max |(p.1:ℝ)| |(p.2:ℝ)| := by
    rw [Int.cast_max,Int.cast_abs,Int.cast_abs]
  rw [← h]
  exact_mod_cast Iff.rfl

def exceptional (D β : ℝ) (p : ℤ × ℤ) :=
  Vertex p.1 p.2 ∧ Resonance β (min β (1/D)) p.1 p.2

theorem exception_iff {β : ℝ} :
    Lumen.Shell.Resonant K D β p.1 p.2 ↔ p ∈ band K ∧ exceptional D β p := by
  rw [mem_band,height,exceptional,Vertex,Lumen.Shell.Resonant]
  simp only [Lumen.Shell.center,center,Resonance,argument,Fejer.Near,Fejer.vertex,and_assoc]

theorem exceptional_card {β : ℝ} (hK : 0 < K) (hD : 1 ≤ D) (he : D^3 = K)
    (hb : 0 < β) (hb' : β ≤ 1) (hs : S ⊆ band K) :
    (#(S.filter (exceptional D β)):ℝ) ≤ 525*π^2*D^5 := by
  apply Lumen.Shell.shell_bound hK hD he hb hb'
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact exception_iff.mpr ⟨hs h1,h2⟩

end Lumen.ShellEnergy
end
