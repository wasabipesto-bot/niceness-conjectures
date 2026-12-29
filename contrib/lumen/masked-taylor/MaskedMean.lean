import ExpStep

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Taylor
open Real (exp)
open Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open Lumen.Tuple (av)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]
variable {t B D M : ℝ}

variable (x : Lower p R r) (w : Words p R m) (hk : k+(n+1) ≤ m)

def clip (l : ℕ) (f : Words p R m → ℝ) (v : Words p R m) :=
  if survives x v l then f v else 0

theorem read_mask (l : ℕ) (f : Words p R m → ℝ) :
    (run x (mask x l (fun v => ↑(f v))) (n+1) k w).re = av x w k n (clip x l f) := by
  have he : mask x l (fun v => ↑(f v)) = fun v => (clip x l f v : ℂ) := by
    funext v
    simp [mask, clip, apply_ite Complex.ofReal]
  rw [he]
  rfl

def deltaPay (z : Test p R) (i : ℕ) (t : ℝ) (v : Words p R m) :=
  exp (t*dev z i (path x v)) * (exp (t*change z i (path x v)) - 1)

include hk

/-- No independence needed. The same mask multiplies the payoff and its linear part. -/
theorem masked_linear (z : Test p R) (hm : Absolute.ChargeBound z M)
    (hi : 2*(r+k+n+1) ≤ p*R)
    (ht : (n+1:ℝ) * |t| * (2*z.arity*(M+1)/p) ≤ 1) :
    let Z := fun v => change z (r+k+n) (path x v)
    let E := exp (t*dev z (r+k) (path x w))
    let L := remainder n t (2*z.arity*(M+1)/p)
    |av x w k n (clip x (k+n) (deltaPay x z (r+k+n) t)) -
      E * (t * av x w k n (clip x (k+n) Z))| ≤
      E * (L * av x w k n (fun v => |Z v|)) := by
  intro Z E L
  let f : Words p R m → ℝ := clip x (k+n) (deltaPay x z (r+k+n) t)
  let g := clip x (k+n) Z
  let err := fun v => f v - E * (t * g v)
  let bound := fun v => E * (L * |Z v|)
  have hm' := hm.1
  have he : ∀ v, agree (path x v) (path x w) (2*(r+k)) → |err v| ≤ bound v := by
    intro v hv
    dsimp only [err,f,g,bound,clip]
    split
    · exact scalar (by positivity) (Absolute.earlier_block z hm (by omega) hv)
        (Absolute.pointwise z hm hi _) ht
    · simp only [mul_zero,sub_zero,abs_zero]
      unfold E L remainder
      positivity
  have ha : |av x w k n err| ≤ av x w k n bound := by
    refine abs_le.mpr ⟨?_,Tuple.mono x w hk fun v hv => (abs_le.mp (he v hv)).2⟩
    have h := Tuple.mono x w hk (f := fun v => (-1)*bound v) (g := err)
      (fun v hv => by simpa using (abs_le.mp (he v hv)).1)
    rwa [Tuple.scale x w hk, neg_one_mul] at h
  dsimp only [err,bound] at ha
  rwa [Tuple.sub x w hk, Tuple.scale x w hk, Tuple.scale x w hk,
    Tuple.scale x w hk, Tuple.scale x w hk] at ha

end Lumen.Taylor
end
