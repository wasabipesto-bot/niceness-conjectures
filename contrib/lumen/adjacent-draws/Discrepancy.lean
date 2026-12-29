import CompareLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open Lumen.Energy (Words rep words spec)
open scoped BigOperators Classical

variable {p R j n : ℕ} [NeZero p] [NeZero R]

/-- Fraction of the entire bin that is nonzero and still unused. -/
def fraction (d : Path p R) (j : ℕ) (s : Fin R) :=
  (#(spare d (2*j) s) : ℝ) / p

def density (p R j : ℕ) := 1 - (2:ℝ)*j/(p*R)

def bad (d : Path p R) (j : ℕ) :=
  ∃ s, (1:ℝ)/10 ≤ density p R j - fraction d j s

theorem test_bin (d : Path p R) (j : ℕ) (s : Fin R) :
    fraction d j s = (#(binSet p R s ∩ history j d j) : ℝ) / p := by
  have he : spare d (2*j) s = binSet p R s ∩ history j d j := by
    ext a
    simp [spare, history]
  rw [fraction, he]

/-- Lower tails of single bins suffice. No joint distribution assumption. -/
theorem enough (d : Path p R) (hd : legal d (2*j))
    (hl : 3/4 ≤ density p R j) (hn : 20*n ≤ p) (h : ¬bad d j) :
    slack d (2*j) n := by
  intro s
  have hs : density p R j - fraction d j s < 1/10 :=
    lt_of_not_ge fun h' => h ⟨s,h'⟩
  have hp := NeZero.pos p
  have ha : (13:ℝ)/20 < fraction d j s := by linarith
  rw [fraction, lt_div_iff₀ (by positivity), remaining hd] at ha
  have hu : 13*p < 20*(available p R s - used d (2*j) s) := by
    have hev : (13:ℝ)*p < 20*((available p R s - used d (2*j) s : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hev
  unfold available at hu
  split at hu <;> omega

/-- Starting mass on the exceptional event, before any further draws. -/
def exceptional (p R j b a₀ : ℕ) [NeZero p] [NeZero R] :=
  𝔼 h : Fin (p^(j-1)),
    let d := rootPath p R j 0 b (a₀+p*h.val)
    if bad d j then mass d (2*j) else (0:ℝ)

end Lumen.Adjacent
end
