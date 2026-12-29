import DeepReadout
import Mathlib.Data.Fintype.Fin

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep
open Niceness

variable {p Q s δ i t x y v C : ℕ}

/-- The current digit sweeps precisely one bin. Nothing is asserted above i. -/
structure Sweep (p Q i v : ℕ) (W : Fin p → ℕ) : Prop where
  lower : ∀ c, W c ≡ v [MOD (p*Q)^i]
  bin : ∀ c, dig (p*Q) (W c) i ≡ dig (p*Q) v i [MOD Q]
  full : ∀ d < p*Q, d ≡ dig (p*Q) v i [MOD Q] → ∃! c, dig (p*Q) (W c) i = d

theorem whole (hp : 0 < p) (hq : 0 < Q) {W : Fin p → ℕ}
    (fix : ∀ c, W c ≡ v [MOD (p*Q)^i*Q])
    (hit : ∀ a b, W a ≡ W b [MOD (p*Q)^(i+1)] → a = b) :
    Sweep p Q i v W := by
  have lower (c) := (splitMod.mp (fix c)).1
  have bin (c) : dig (p*Q) (W c) i ≡ dig (p*Q) v i [MOD Q] := by
    unfold dig Nat.ModEq
    rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod]
    exact (splitMod.mp (fix c)).2
  have inj : Function.Injective (fun c => dig (p*Q) (W c) i) := by
    intro a b he
    apply hit
    rw [pow_succ]
    exact splitMod.mpr ⟨(lower a).trans (lower b).symm, he⟩
  let f : Fin p → Fin p := fun c => ⟨dig (p*Q) (W c) i / Q,
    (Nat.div_lt_iff_lt_mul hq).mpr (Nat.mod_lt _ (Nat.mul_pos hp hq))⟩
  have fi : Function.Injective f := by
    intro a b he
    exact inj (Nat.ext_div_modEq (congrArg Fin.val he) ((bin a).trans (bin b).symm))
  refine ⟨lower,bin,?_⟩
  intro d hd hb
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective fi
    ⟨d/Q,(Nat.div_lt_iff_lt_mul hq).mpr hd⟩
  have he : dig (p*Q) (W c) i = d :=
    Nat.ext_div_modEq (congrArg Fin.val hc) ((bin c).trans hb.symm)
  exact ⟨c,he,fun _ hh => inj (hh.trans he.symm)⟩

/-- Inside one unit residue class the other factor of x³-y³ is a unit. -/
theorem cube_cancel (h3 : p.Coprime 3) (hv : p.Coprime v)
    (hx : x ≡ v [MOD p]) (hy : y ≡ v [MOD p])
    (hc : x^3 ≡ y^3 [MOD p^t]) : x ≡ y [MOD p^t] := by
  have hr : x^2 + x*y + y^2 ≡ 3*v^2 [MOD p] := by
    rw [show 3*v^2 = v^2+v*v+v^2 by ring]
    exact ((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)
  have hu : p.Coprime (x^2 + x*y + y^2) := by
    apply Nat.Coprime.symm
    unfold Nat.Coprime
    rw [hr.gcd_eq]
    exact (h3.mul_right (hv.pow_right _)).symm
  apply Nat.ModEq.cancel_right_of_coprime (hu.pow_left t).gcd_eq_one
  convert hc.add_right (x^2*y + x*y^2) using 1 <;> ring

theorem lower_bin (co : p.Coprime Q)
    (hx : x ≡ y [MOD p^(2*s+i)]) (hy : x ≡ y [MOD Q^(i+1-(s-3*δ))]) :
    readout p Q s δ x ≡ readout p Q s δ y [MOD (p*Q)^i*Q] := by
  suffices hc : Q^(s-3*δ)*x^3 ≡ Q^(s-3*δ)*y^3 [MOD p^(2*s)*((p*Q)^i*Q)] from
    (splitMod.mp hc).2
  rw [mul_pow, mul_assoc (p^i), ← pow_succ, ← mul_assoc, ← pow_add]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _)).mp
  refine ⟨(hx.pow 3).mul_left _,?_⟩
  have hh := (hy.pow 3).mul_left' (Q^(s-3*δ))
  rw [← pow_add] at hh
  exact hh.of_dvd (pow_dvd_pow _ (by omega))

theorem recover (co : p.Coprime Q) (h3 : p.Coprime 3) (hv : p.Coprime v)
    (ht : 0 < 2*s+i)
    (hx : x ≡ v [MOD p^(2*s+i)]) (hy : y ≡ v [MOD p^(2*s+i)])
    (he : readout p Q s δ x ≡ readout p Q s δ y [MOD (p*Q)^(i+1)]) :
    x ≡ y [MOD p^(2*s+i+1)] := by
  have hd : p ∣ p^(2*s+i) := by simpa using pow_dvd_pow p ht
  apply cube_cancel h3 hv (hx.of_dvd hd) (hy.of_dvd hd)
  apply Nat.ModEq.cancel_left_of_coprime ((co.pow_left _).pow_right (s-3*δ)).gcd_eq_one
  rw [add_assoc, pow_add p (2*s)]
  rw [mul_pow] at he
  apply splitMod.mpr
  exact ⟨(((hx.trans hy.symm).of_dvd (pow_dvd_pow p (by omega))).pow 3).mul_left _,
    he.of_mul_right _⟩

/-- Free higher p-digits are allowed separately for every child. -/
theorem sweep (hp : 0 < p) (hq : 0 < Q) (co : p.Coprime Q)
    (h3 : p.Coprime 3) (hv : p.Coprime v) (hu : p.Coprime C)
    (ht : 0 < 2*s+i) {z : Fin p → ℕ}
    (step : ∀ c, z c ≡ v + p^(2*s+i)*(C*c.val) [MOD p^(2*s+i+1)])
    (keep : ∀ c, z c ≡ v [MOD Q^(i+1-(s-3*δ))]) :
    Sweep p Q i (readout p Q s δ v) (fun c => readout p Q s δ (z c)) := by
  have lo (c) : z c ≡ v [MOD p^(2*s+i)] := by
    have he := step c
    rw [pow_succ] at he
    exact (he.of_mul_right _).trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  refine whole hp hq (fun c => lower_bin co (lo c) (keep c)) ?_
  intro a b hab
  have he := (step a).symm.trans ((recover co h3 hv ht (lo a) (lo b) hab).trans (step b))
  rw [pow_succ] at he
  have hh := Nat.ModEq.mul_left_cancel' (pow_pos hp _).ne'
    (Nat.ModEq.add_left_cancel' _ he)
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one hh).eq_of_lt_of_lt
    a.isLt b.isLt)

end Lumen.Deep
