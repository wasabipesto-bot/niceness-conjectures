import TupleDrift

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

def rateK (n : ℕ) : ℝ :=
  3*n*(Avoid.constant n+1) + 4*(n:ℝ)^2*(3^(2*(n+1)) + (n+1:ℝ))

theorem coefficient (n : ℕ) : 0 ≤ Avoid.constant n := by
  have hv : 0 ≤ (3/2:ℝ)^(2*(n+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold Avoid.constant
  positivity

theorem rate_bound (z : Test p R) (hz : z.arity ≤ n) (ha : aligned z (j+n))
    (hu : 3/4 ≤ u) (hd : 0 ≤ D) :
    let A := #(live z (j+n))
    tolerance p R n A u D + budget z j (j+n) + leading p R A u * D ≤
      rateK n * (D+1/p) / ((p:ℝ)*R) := by
  let A := (#(live z (j+n)) : ℝ)
  let b := (p:ℝ)*R
  let C := (3:ℝ)^(2*(n+1))
  let E := D+1/(p:ℝ)
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hr : (1:ℝ) ≤ R := by exact_mod_cast NeZero.pos R
  have hpb : (p:ℝ) ≤ b := le_mul_of_one_le_right hp.le hr
  have hb := hp.trans_le hpb
  have he : 1/b ≤ E := (one_div_le_one_div_of_le hp hpb).trans (le_add_of_nonneg_left hd)
  have hde : D ≤ E := le_add_of_nonneg_right (by positivity)
  have he' := hd.trans hde
  have hA : A ≤ n := by unfold A; exact_mod_cast (size_live z (j+n)).trans hz
  have h0 : 0 ≤ A := by unfold A; positivity
  have hK := coefficient n
  have hu' : 0 < u := by linarith
  have hl : 2*A/u ≤ 3*(n:ℝ) := by
    apply (div_le_iff₀ hu').mpr
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ n by positivity)]
  have main : 2*A * singleErr p R n u D + leading p R #(live z (j+n)) u * D ≤
      3*n*(Avoid.constant n+1)*E/b := by
    calc
      _ = (2*A/u) * (Avoid.constant n*E + D) / b := by
        unfold singleErr leading
        dsimp only [b,A,E]
        ring
      _ ≤ _ := by
        rw [mul_assoc (3*(n:ℝ)),add_mul,one_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hl (add_le_add le_rfl hde) (by positivity) (by positivity)) hb.le
  have hsq : A^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ h0 hA _
  have pairB : A^2 * pairErr p R n ≤ 4*(n:ℝ)^2*C*E/b := by
    calc
      _ = 4*A^2*C*(1/b)/b := by
        unfold pairErr
        rw [Nat.cast_mul]
        dsimp only [C,b]
        ring
      _ ≤ _ := by
        have hc : 0 ≤ C := by unfold C; positivity
        gcongr
  have budgetB : budget z j (j+n) ≤ 4*(n:ℝ)^2*((n:ℝ)+1)*E/b := by
    have hsize : (z.arity:ℝ) - 1 ≤ n := by
      have hle : (z.arity:ℝ) ≤ n := by exact_mod_cast hz
      linarith
    have hw := amp_range z
    have hv : 4 * amp z * A ≤ 4*(n:ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h0 hw.2).trans hA) (by norm_num)
    have hterm : 4*amp z*A*((z.arity:ℝ)-1) ≤ 4*(n:ℝ)^2 := by
      have ht := mul_le_mul_of_nonneg_left hsize
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hw.1) h0)
      exact ht.trans ((mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ n)).trans_eq (by ring))
    rw [budget,active_eq z ha,show j+n+1-j=n+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    calc
      _ ≤ 4*(n:ℝ)^2*((n:ℝ)+1)/b^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (by positivity)) (sq_nonneg _)
      _ = 4*(n:ℝ)^2*((n:ℝ)+1)*(1/b)/b := by ring
      _ ≤ _ := by gcongr
  change 2*A * singleErr p R n u D + A^2 * pairErr p R n + budget z j (j+n) +
    leading p R #(live z (j+n)) u * D ≤
    (3*n*(Avoid.constant n+1) + 4*(n:ℝ)^2*(C+(n+1:ℝ)))*E/b
  simp only [add_mul,mul_add,add_div] at main pairB budgetB ⊢
  linarith only [main,pairB,budgetB]

variable (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m)
  (hk : k+(n+1) ≤ m) (hw : Narrow.Windows p R n l t)
  (h : Fine.Balanced (path x w) (2*r+2*k) (2*(n+1)) u D)
  (ht : Avoid.WordTests p R n (Avoid.alphabet (path x w) (2*r+2*k)) u D)

include hc hk hw h ht

theorem uniform_drift (z : Test p R) (hz : z.arity ≤ n) (hin : distinct z)
    (ha : aligned z (r+k+n)) (hu : u = Family.density (p*R) (r+k))
    (hi : 2*(r+k+n+1) ≤ p*R) (hd : |dev z (r+k) (path x w)| ≤ D) :
    |(run x (mask x (k+n) (fun v => ↑(change z (r+k+n) (path x v)))) (n+1) k w).re| ≤
      rateK n * (D+1/p) / ((p:ℝ)*R) :=
  (drift hc x w hk hw h ht z hz hin ha hu hi hd).trans
    (rate_bound z hz ha h.lo (Fine.error_nonneg h))

end Lumen.Tuple
end
