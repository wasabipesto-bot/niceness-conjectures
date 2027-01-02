import CRPChord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D : Finset ℕ}

def repeats (q B : ℝ) (b P Q : ℕ) (D : Finset ℕ) (u v : ℕ) :=
  (both q B b P Q D u v).filter fun i => label q B b P Q i = i

theorem front {s : Span} (hs : Fits s) :
    (digit s:ℝ) ≤ s.lo ∧ s.lo < digit s + (1/2:ℝ) :=
  ⟨Nat.floor_le hs.nonneg,by linarith only [hs.wide,hs.top]⟩

variable (c : Cover q B b P Q u v)
include c

theorem starts (hi : i ∈ repeats q B b P Q D u v) :
    (fast q B b P i).lo ∈ cut P b u v ∧
    (b:ℝ)*P+i ≤ (fast q B b P i).lo ∧ (fast q B b P i).lo < (b:ℝ)*P+i+1/2 ∧
    (b:ℝ)*Q+i ≤ (slow q B b P i).lo ∧ (slow q B b P i).lo < (b:ℝ)*Q+i+1/2 := by
  obtain ⟨hm,he⟩ := mem_filter.mp hi
  have hk := (mem_filter.mp hm).1
  have sw : Fits (slow q B b P i) := (chosen c hk).slow
  have h1 := front (chosen c hk).fast
  have h2 := front sw
  rw [digit_eq c hk,Nat.cast_add,Nat.cast_mul] at h1
  rw [(label_spec c hk).1,he,Nat.cast_add,Nat.cast_mul] at h2
  refine ⟨?_,h1.1,h1.2,h2⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hk).1
  have hh : (i:ℝ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt hu
  rw [cut,Set.mem_Icc,origin,origin]
  exact ⟨le_trans (add_le_add le_rfl (Nat.cast_le.mpr hl)) h1.1,
    by linarith only [h1.2,hh]⟩

theorem distance (ha : Away q B b P u v K) (hK : 0 < K)
    (hi : i ∈ repeats q B b P Q D u v) (hj : j ∈ repeats q B b P Q D u v) (h : i < j) :
    j < i+K := by
  obtain ⟨hi',xi,xi',yi,yi'⟩ := starts c hi
  obtain ⟨hj',xj,xj',yj,yj'⟩ := starts c hj
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
  have h1 : (fast q B b P j).lo - (fast q B b P i).lo ≤ (j:ℝ)-i+1/2 :=
    by linarith only [xi,xj']
  have h2 : (j:ℝ)-i-1/2 < (slow q B b P j).lo - (slow q B b P i).lo :=
    by linarith only [yi',yj]
  have h3 := rises c ha hi' hj' (by linarith only [xi',xj,hij])
  change (K:ℝ)*((slow q B b P j).lo - (slow q B b P i).lo) ≤ _ at h3
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h4 := mul_lt_mul_of_pos_left h2 (by linarith : (0:ℝ) < K)
  have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp)
  have hw : (j:ℝ) < (i:ℝ)+K := by linarith only [h3,h4,h5]
  exact_mod_cast hw

end Lumen.ChildRepeats
end
