import Lifts
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

def band (T M a : ℕ) : Finset ℕ := (range T).filter (fun x => x ≡ a [MOD M])

theorem mem_band {x T M a : ℕ} : x ∈ band T M a ↔ x < T ∧ x ≡ a [MOD M] := by
  simp [band]

theorem recover {x y M : ℕ} (h : x ≡ y [MOD M]) (e : x/M = y/M) : x = y := by
  calc
    x = x%M + M*(x/M) := (Nat.mod_add_div ..).symm
    _ = y%M + M*(y/M) := by rw [show x%M = y%M from h, e]
    _ = y := Nat.mod_add_div ..

/-- Count parameters q such that a % M + M*q < T, including when there are none. -/
theorem rounding (T M a : ℕ) (hm : 0 < M) :
    #(band T M a) * M < T + M ∧ T < (#(band T M a) + 1) * M := by
  have ha := Nat.mod_lt a hm
  let U := T + M - 1 - a%M
  have count : #(band T M a) = #(range (U/M)) := by
    apply card_bij (fun x _ => x/M)
    · intro x hx
      obtain ⟨lt, e⟩ := mem_band.mp hx
      have eq := Nat.mod_add_div x M
      rw [show x%M = a%M from e, mul_comm] at eq
      rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hm, add_mul, one_mul]
      unfold U
      omega
    · intro x hx y hy e
      exact recover ((mem_band.mp hx).2.trans (mem_band.mp hy).2.symm) e
    · intro q hq
      rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hm, add_mul, one_mul] at hq
      unfold U at hq
      refine ⟨a%M + M*q, mem_band.mpr ⟨by rw [mul_comm]; omega, ?_⟩, ?_⟩
      · simp [Nat.ModEq]
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, zero_add]
  rw [count, card_range]
  have h₁ := Nat.div_mul_le_self U M
  have h₂ : U < (U/M+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  unfold U at *
  omega

def words (p R n D a : ℕ) := band ((p*R)^n) (R^n*D) a

theorem counts (p R n D a : ℕ) (hr : 0 < R) (hd : 0 < D) :
    #(words p R n D a) * D < p^n + D ∧ p^n < (#(words p R n D a) + 1) * D := by
  have ⟨l,u⟩ := rounding ((p*R)^n) (R^n*D) a (by positivity)
  unfold words
  constructor
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < R^n)).mp
    convert l using 1 <;> ring
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < R^n)).mp
    convert u using 1 <;> ring

theorem ordinary (p R n a : ℕ) (hr : 0 < R) : #(words p R n 1 a) = p^n := by
  have := counts p R n 1 a hr (by decide)
  omega

/-- A representative for C − t modulo M. -/
def shift (C t M : ℕ) := C + (M - t%M)

theorem mem_shift {C t M x : ℕ} (hm : 0 < M) :
    x ≡ shift C t M [MOD M] ↔ x + t ≡ C [MOD M] := by
  have e : shift C t M + t ≡ C [MOD M] := by
    unfold shift
    rw [add_assoc]
    have he : t ≡ t%M [MOD M] := (Nat.mod_mod ..).symm
    have h : M - t%M + t ≡ 0 [MOD M] := by
      apply (he.add_left (M - t%M)).trans
      rw [Nat.sub_add_cancel (Nat.mod_lt t hm).le]
      simp [Nat.ModEq]
    simpa using h.add_left C
  exact ⟨fun h => (h.add_right t).trans e,
    fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (h.trans e.symm)⟩


/-- Offset of the next digit is prescribed before either letter in the pair is drawn. -/
def fits (p R n C s w : ℕ) : Prop := w + (p*R)^n*s ≡ C [MOD R^(n+1)]

def residue (p R n C s : ℕ) := shift C ((p*R)^n*s) (R^(n+1))

theorem prescribed (p R n C s : ℕ) (hr : 0 < R) :
    (words p R n 1 C).filter (fits p R n C s) = words p R n R (residue p R n C s) := by
  ext w
  simp only [words, mem_filter, mem_band, residue, mul_one, ← pow_succ,
    mem_shift (by positivity : 0 < R^(n+1)), fits]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have h₁ : R^n ∣ (p*R)^n*s := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
    (dvd_mul_left R p) n) _
  have h₂ : w + (p*R)^n*s ≡ w [MOD R^n] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr h₁).add_left w
  exact h₂.symm.trans (h.2.of_dvd (pow_dvd_pow R (by omega)))

/-- No assumption of a free carry or of a prime R. -/
theorem unique_offset {p R n C w : ℕ} (hr : 0 < R) (hc : R.Coprime p)
    (hw : w ∈ words p R n 1 C) : ∃! s : ℕ, s < R ∧ fits p R n C s w := by
  let t := shift C w (R^(n+1))
  have et : t + w ≡ C [MOD R^(n+1)] := (mem_shift (by positivity)).mp (Nat.ModEq.refl _)
  have hw' := (mem_band.mp hw).2
  rw [mul_one] at hw'
  have ht : R^n ∣ t := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel hw'
    rw [zero_add]
    exact et.of_dvd (pow_dvd_pow R (by omega))
  let f : Fin R → Fin R := fun s => ⟨(p^n*s.val)%R, Nat.mod_lt _ hr⟩
  have hf : Function.Injective f := by
    intro i j h
    have e : p^n*i.val ≡ p^n*j.val [MOD R] := congrArg Fin.val h
    have eq : i.val%R = j.val%R := Nat.ModEq.cancel_left_of_coprime (hc.pow_right n) e
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using eq)
  obtain ⟨s,hs⟩ := Finite.surjective_of_injective hf ⟨t/R^n%R,Nat.mod_lt _ hr⟩
  have he : p^n*s.val ≡ t/R^n [MOD R] := congrArg Fin.val hs
  have hfit : fits p R n C s.val w := by
    have h := he.mul_left' (R^n)
    rw [Nat.mul_div_cancel' ht, ← mul_assoc, ← mul_pow, mul_comm R p, ← pow_succ] at h
    exact (h.add_left w).trans (by rw [add_comm w]; exact et)
  refine ⟨s.val,⟨s.isLt, hfit⟩,?_⟩
  rintro y ⟨hy, ey⟩
  have e : y%R = s.val%R := (Lumen.Offset.offset hr hc).mp (ey.trans hfit.symm)
  simpa [Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt s.isLt] using e

theorem completion {p R n C w s : ℕ} (hr : 0 < R) (hc : R.Coprime p)
    (hs : s < R) (hw : fits p R n C s w) (d : ℕ) :
    fits p R n C d w ↔ d%R = s := by
  rw [← Nat.mod_eq_of_lt hs] -- only the right side contains s
  exact ⟨fun h => (Lumen.Offset.offset hr hc).mp (h.trans hw.symm),
    fun h => ((Lumen.Offset.offset hr hc).mpr h).trans hw⟩

theorem offset_mass (p R n C s : ℕ) (hr : 0 < R) :
    let F := (words p R n 1 C).filter (fits p R n C s)
    #F * R < #(words p R n 1 C) + R ∧ #(words p R n 1 C) < (#F+1)*R := by
  rw [prescribed _ _ _ _ _ hr, ordinary _ _ _ _ hr]
  exact counts _ _ _ _ _ hr hr

end Lumen.Narrow
