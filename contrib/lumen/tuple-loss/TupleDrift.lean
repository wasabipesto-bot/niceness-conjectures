import TupleLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

/-- An ordinary centre moves in every coordinate. Weighted centres freeze on time. -/
def aligned (z : Test p R) (i : ℕ) :=
  z.weightedCenter = false → ∀ q, i < z.due q

omit [NeZero p] [NeZero R] in
theorem active_eq (z : Test p R) (ha : aligned z i) : active z i = live z i := by
  ext q
  simp only [active,mem_filter,mem_univ,true_and,moves,live_iff]
  exact ⟨fun h => h.elim (fun h' => ha h' q) id, Or.inr⟩

omit [NeZero p] [NeZero R] in
theorem linear_eq (z : Test p R) (ha : aligned z i) (hu : u = Family.density (p*R) j) :
    linear z j i = leading p R #(live z i) u * center j z := by
  rw [linear,leading,hu,active_eq z ha,Nat.cast_mul]
  ring

variable (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
  (hk : k+(n+1) ≤ m) (hw : Narrow.Windows p R n l t)
  (h : Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
  (ht : Avoid.WordTests p R n (Avoid.alphabet (path x w) (2*r+2*k)) u D)

include hc hk hw h ht

/-- Keep the restoring term. The signed error from moving the centre is one-sided. -/
theorem restore (z : Test p R) (hz : z.arity ≤ n) (hin : distinct z)
    (ha : aligned z (r+k+n)) (hu : u = Family.density (p*R) (r+k))
    (hi : 2*(r+k+n+1) ≤ p*R) :
    let i := r+k+n
    let A := #(live z i)
    let E := tolerance p R n A u D
    av x w k n (fun v => change z i (path x v)) +
      leading p R A u * dev z (r+k) (path x w) ∈ Set.Icc (-E-budget z (r+k) i) E := by
  dsimp only
  have he := abs_le.mp (expected_loss hc x w hk hw h ht z hz hin)
  have hh := correction z (show r+k ≤ r+k+n by omega) hi
  rw [linear_eq z ha hu] at hh
  unfold change dev
  rw [sub x w hk (fun _ => center (r+k+n) z - center (r+k+n+1) z)
    (fun v => lost z (r+k+n) (path x v)),const_av x w hk hc h]
  constructor <;> linarith only [he.1,he.2,hh.1,hh.2]

/-- The mask checks the cap through the shorter depth, before the last pair. -/
theorem drift (z : Test p R) (hz : z.arity ≤ n) (hin : distinct z)
    (ha : aligned z (r+k+n)) (hu : u = Family.density (p*R) (r+k))
    (hi : 2*(r+k+n+1) ≤ p*R) (hd : |dev z (r+k) (path x w)| ≤ D) :
    let i := r+k+n
    let A := #(live z i)
    |(run x (mask x (k+n) (fun v => ↑(change z i (path x v)))) (n+1) k w).re| ≤
      tolerance p R n A u D + budget z (r+k) i + leading p R A u * D := by
  dsimp only
  rw [Fine.unmask x w hk h (by omega : n ≤ n+1)]
  change |av x w k n (fun v => change z (r+k+n) (path x v))| ≤ _
  have he := restore hc x w hk hw h ht z hz hin ha hu hi
  dsimp only at he
  have hm : 0 ≤ leading p R #(live z (r+k+n)) u := by
    have hv : 0 < u := by linarith [h.lo]
    unfold leading
    positivity
  have hb := (correction z (show r+k ≤ r+k+n by omega) hi)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hm
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hm
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hb.1,hb.2,hl,hr]

end Lumen.Tuple
end
