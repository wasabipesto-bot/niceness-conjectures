import BinTest
import WordTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Absolute (ChargeBound)
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

abbrev Index (p R n s : ℕ) :=
  (Fin R × Fin (s+1)) ⊕ Fin (R^n) ⊕ Fin (R^(n+1)) ⊕ Fin ((p*R)^40)

abbrev Extras (p R : ℕ) := Fin ((p*R)^40) → Test p R

def family (n s : ℕ) (extra : Extras p R) : Tests p R n s
  | .inl (c,t) => bin p R c t
  | .inr (.inl a) => word p R n 1 a s
  | .inr (.inr (.inl a)) => word p R n R a s
  | .inr (.inr (.inr a)) => extra a

/-- Both signs occur in Slot, so this maximum equals the largest absolute error. -/
def discrepancy (Z : Tests p R n s) (j : ℕ) (d : Path p R) :=
  univ.sup' univ_nonempty (fun a : Slot p R n s => Family.sign (dev (Z a.2) j d) a.1)

variable {d : Path p R} {D M : ℝ}

theorem bound_iff (Z : Tests p R n s) :
    discrepancy Z j d ≤ D ↔ ∀ a, |dev (Z a) j d| ≤ D := by
  unfold discrepancy
  rw [sup'_le_iff]
  constructor
  · intro h a
    exact abs_le.mpr ⟨neg_le.mp (h (false,a) (mem_univ _)),h (true,a) (mem_univ _)⟩
  · rintro h ⟨b,a⟩ _
    cases b
    · exact neg_le.mpr (abs_le.mp (h a)).1
    · exact (abs_le.mp (h a)).2

theorem attained (Z : Tests p R n s) (j : ℕ) (d : Path p R) :
    ∃ a : Slot p R n s, discrepancy Z j d = Family.sign (dev (Z a.2) j d) a.1 := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty
    (fun a : Slot p R n s => Family.sign (dev (Z a.2) j d) a.1)
  exact ⟨a,ha⟩

variable (extra : Extras p R)

theorem balance (hj : j ≤ s) (hd : legal d (2*j)) (hu : 3/4 ≤ density (p*R) j)
    (hb : 20*(2*(n+1)) ≤ 3*p) (hD : D ≤ 1/10)
    (he : discrepancy (family n s extra) j d ≤ D) :
    Fine.Balanced d (2*j) (2*(n+1)) (density (p*R) j) D := by
  refine ⟨hd,hu,sub_le_self _ (by positivity),hD,hb,fun c => ?_⟩
  have h := (bound_iff _).mp he (.inl (c,⟨s,by omega⟩))
  change |value (bin p R c s) j d - center j (bin p R c s)| ≤ D at h
  rwa [bin_value, bin_center, min_eq_left hj] at h

theorem coverage (n s : ℕ) {E : ℕ} (hE : E = 1 ∨ E = R) (C : ℕ) :
    ∃ a, family n s extra a = word p R n E C s := by
  have hR := NeZero.pos R
  have eq : word p R n E (C % (R^n*E)) s = word p R n E C s := by
    unfold word
    rw [reduce]
  rcases hE with h|h <;> subst E
  · exact ⟨.inr (.inl ⟨C % (R^n*1),by rw [mul_one]; exact Nat.mod_lt _ (by positivity)⟩),eq⟩
  · exact ⟨.inr (.inr (.inl ⟨C % (R^n*R),by rw [pow_succ]; exact Nat.mod_lt _ (by positivity)⟩)),eq⟩

theorem word_tests (hj : j ≤ s) (he : discrepancy (family n s extra) j d ≤ D) :
    Avoid.WordTests p R n (Avoid.alphabet d (2*j)) (density (p*R) j) D := by
  intro E hE C
  obtain ⟨a,ha⟩ := coverage extra n s hE C
  have h := (bound_iff _).mp he a
  rw [ha, dev, word_value d n E C hj, word_center] at h
  exact h

end Lumen.Indexed
end
