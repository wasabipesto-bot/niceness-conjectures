import InitialRecords

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

/-- Same empty list as vacant, but with the ordinary centre. -/
def emptyTest (p R : ℕ) : Test p R := { Indexed.vacant p R with weightedCenter := false }

omit [NeZero p] [NeZero R] in
theorem empty_ready (n i : ℕ) (hm : 0 ≤ M) :
    Indexed.Ready (emptyTest p R) n i M :=
  ⟨⟨hm,fun q => Fin.elim0 q⟩,Nat.zero_le _,fun a => Fin.elim0 a,fun _ q => Fin.elim0 q⟩

theorem empty_dev (i : ℕ) (x : Path p R) : dev (emptyTest p R) i x = -1 := by
  simp [dev,Moving.value,center,emptyTest,Indexed.vacant]

variable (extra : Extras p R) (v : ℕ → ℕ) (a₀ : ℕ)

theorem empty_exp (n s i : ℕ) (x : Path p R) (t : ℝ)
    (h : ∃ a, extra a = emptyTest p R) :
    exp t ≤ potential (family n s extra) i t x := by
  obtain ⟨a,ha⟩ := h
  let z : Slot p R n s := (false, .inr (.inr (.inr a)))
  have he : exp t = exp (Family.sign t z.1 * dev (family n s extra z.2) i x) := by
    simp [z, Family.sign, family, ha, empty_dev]
  rw [he]
  exact single_le_sum (f:=fun b : Slot p R n s =>
    exp (Family.sign t b.1 * dev (family n s extra b.2) i x))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ z)

/-- Ready on its own does not control an ordinary centre's missing mass. -/
theorem obstruction {a : ℕ} (hp : 5 ≤ p) (hr : R ≤ p^a) (hs : 8*s ≤ p*R)
    (hl : 10000 ≤ log p) (hb : (↑((a+1)*(n+46)):ℝ) ≤ log p)
    (h : ∃ z, extra z = emptyTest p R) (hk : 0 ≤ K) (hi : 1 ≤ i) (his : i ≤ s)
    (ht : 1 ≤ Tail.total p R v a₀ i) :
    (p:ℝ)*Fintype.card (Slot p R n s) < A (family n s extra) v a₀ K i := by
  have h₁ := Tail.startup hp hr hs hl hb le_rfl
  have h₂ := Tail.cubic hl
  have h₃ : exp (log p/4) ≤ temp p R s K i := by
    simpa [temp,temperature] using cooling p R s hk his
  have h₄ : (p:ℝ)*Fintype.card (Slot p R n s) ≤ exp ((log p)^3) := by
    linarith only [h₁, show 0 ≤ (n:ℝ)*p*Fintype.card (Slot p R n s) by positivity]
  have h₅ : (log p)^3 < temp p R s K i := by linarith [Real.exp_pos (log p/4)]
  refine lt_of_le_of_lt h₄ ((Real.exp_lt_exp.mpr h₅).trans_le ?_)
  refine (le_mul_of_one_le_left (Real.exp_pos _).le ht).trans ?_
  rw [A,level,ite_eq_right (by omega),Tail.total]
  unfold nu
  rw [expect_mul]
  apply expect_le_expect
  intro z _
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (empty_exp extra n s i _ _ h) (Adjacent.nonneg _ _)

end Lumen.Initial
end
