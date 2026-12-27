import Clearing
import Components
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Lattice.Fold

/- Contributor: Lumen, model GPT-6
   Quantifier order and the progression consequence. The analytic
   assembly for a family is an explicit hypothesis, never inferred. -/
namespace Lumen.LinearGuard

def admissible (b : ℕ) : Prop := b % 4 ≠ 3 ∧ b % 5 ≠ 1

def large (K b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ b → K ≤ p^b.factorization p

def grows (F : ℕ → Prop) : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ b : ℕ, N ≤ b → F b → large K b

theorem inputs (F : ℕ → Prop) (hg : grows F) {C η : ℝ}
    (hC : 0 ≤ C) (he : 0 < η) (he' : η ≤ 1/20) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → F b →
      large (2^200) b ∧
      (∀ w : ℕ, w < guard η b / 2 + 1 → Cleared b (guard η b - w) (height C b)) ∧
      (∀ m r : ℕ, 192 ≤ m → r ≤ 6*m → (b^r).divisors.card ^ 16 ≤ b^m) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (Real.exp (4*C/η))
  obtain ⟨L,hL⟩ := exists_nat_ge (20/η)
  obtain ⟨N,hN⟩ := hg (max (2^200) K)
  refine ⟨max (max 1 L) N, ?_⟩
  intro b h hb
  have h1 : 1 ≤ b := le_trans (le_max_left _ L) ((le_max_left _ N).trans h)
  have hb0 : b ≠ 0 := Nat.ne_of_gt h1
  have h2 : L ≤ b := le_trans (le_max_right 1 _) ((le_max_left _ N).trans h)
  have h3 := hN b ((le_max_right _ _).trans h) hb
  have h4 : large (2^200) b :=
    fun p hp hpb => (le_max_left _ K).trans (h3 p hp hpb)
  refine ⟨h4, ?_, fun _ _ hm hr => tv hb0 hm hr h4⟩
  intro w hw
  have hs : 20 ≤ η*b := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hL.trans (by exact_mod_cast h2)
  apply clear hb0
  intro p hp hpb
  apply constant hC he he' hs hw
  exact hK.trans (by exact_mod_cast (le_max_right _ K).trans (h3 p hp hpb))

/-- Even family-dependent asymptotic constants suffice. -/
theorem cutoff (P : ℕ → Prop)
    (assembly : ∀ F : ℕ → Prop, (∀ b, F b → admissible b) → grows F →
      ∃ N : ℕ, ∀ b : ℕ, N ≤ b → F b → P b) :
    ∃ K N : ℕ, ∀ b : ℕ, N ≤ b → admissible b → large K b → P b := by
  by_contra! h
  choose f hf using (fun n => h n n)
  have hg : grows (fun b => ∃ n, f n = b) := by
    intro K
    refine ⟨(Finset.range K).sup f + 1, ?_⟩
    rintro _ hb ⟨n, rfl⟩
    have hn : K ≤ n := by
      by_contra! hn
      exact Nat.not_lt_of_ge (Finset.le_sup (f := f) (Finset.mem_range.mpr hn)) hb
    exact fun p hp hpb => hn.trans ((hf n).2.2.1 p hp hpb)
  obtain ⟨N,hN⟩ := assembly (fun b => ∃ n, f n = b) (by
    rintro _ ⟨n, rfl⟩
    exact (hf n).2.1) hg
  exact (hf N).2.2.2 (hN (f N) (hf N).1 ⟨N, rfl⟩)

/-- The progression needs no distribution theorem for primes. -/
theorem multiples (K N : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ b : ℕ, 0 < b → M ∣ b → N ≤ b ∧ admissible b ∧ large K b := by
  let M := 20*(N+1)*Nat.factorial K ^ K
  have hpos := Nat.factorial_pos K
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M, hm, ?_⟩
  intro b hb hd
  have h20 : 20 ∣ b := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd
  have hN : N+1 ∣ b := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd
  have h4 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ 20) h20)
  have h5 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 5 ∣ 20) h20)
  refine ⟨Nat.le_of_succ_le (Nat.le_of_dvd hb hN), by unfold admissible; omega, ?_⟩
  intro p hp hpb
  by_cases hs : p ≤ K
  · have hd' : p^K ∣ b :=
      dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hs) K)
        (dvd_trans (dvd_mul_left _ _) hd)
    exact (Nat.lt_two_pow_self (n := K)).le.trans ((Nat.pow_le_pow_left hp.two_le K).trans
      (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hb.ne').mp hd')))
  · have he := hp.factorization_pos_of_dvd hb.ne' hpb
    exact (le_of_not_ge hs).trans (by simpa using Nat.pow_le_pow_right hp.pos he)

theorem progression (P : ℕ → Prop)
    (assembly : ∀ F : ℕ → Prop, (∀ b, F b → admissible b) → grows F →
      ∃ N : ℕ, ∀ b : ℕ, N ≤ b → F b → P b) :
    ∃ M : ℕ, 0 < M ∧ ∀ b : ℕ, 0 < b → M ∣ b → P b := by
  obtain ⟨K,N,h⟩ := cutoff P assembly
  obtain ⟨M,hM,hm⟩ := multiples K N
  refine ⟨M,hM,?_⟩
  intro b hb hd
  obtain ⟨hn,ha,hl⟩ := hm b hb hd
  exact h b hn ha hl

end Lumen.LinearGuard
