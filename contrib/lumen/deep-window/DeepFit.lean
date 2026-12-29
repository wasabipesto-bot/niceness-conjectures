import DeepZones
import Mathlib.Tactic.Linarith

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep

variable {p Q s δ e u m a C L : ℕ}

/-- Finite version of the split bound. Use any integer L with p^L ≤ Q.
    At the least split, both inequalities needed for D1–D4 follow. -/
theorem parameters (hp : 0 < p) (hQ : p^L ≤ Q) (hL : 6 ≤ L) (hs : 16 ≤ s) :
    ∃ d : ℕ, (p*Q)*p^(2*s) ≤ Q^d*p^(3*d) ∧
      (∀ j, (p*Q)*p^(2*s) ≤ Q^j*p^(3*j) → d ≤ j) ∧
      d ≤ (2*s+2*L+3)/(L+3) ∧ 3*d < s ∧ s ≤ 2*(s-d) := by
  let k := (2*s+2*L+3)/(L+3)
  have lo : 2*s+L+1 ≤ (L+3)*k := by
    have hdiv := Nat.div_add_mod (2*s+2*L+3) (L+3)
    have hmod := Nat.mod_lt (2*s+2*L+3) (by omega : 0 < L+3)
    unfold k
    omega
  have hi : 3*k < s := by
    apply Nat.lt_of_mul_lt_mul_left (a := L+3)
    have h : (L+3)*k ≤ 2*s+2*L+3 := Nat.mul_div_le _ _
    -- (L-3)s > 6L+9 from (L-6)s ≥ 16(L-6) and 3s ≥ 48.
    have h' := Nat.mul_le_mul_right (L-6) hs
    rw [Nat.mul_sub, Nat.mul_sub] at h'
    rw [Nat.mul_left_comm]
    rw [Nat.add_mul L 3 s]
    nlinarith
  have hk : 1 ≤ k := by
    by_contra! hh
    rw [show k = 0 by omega, mul_zero] at lo
    omega
  have bound : (p*Q)*p^(2*s) ≤ Q^k*p^(3*k) := by
    have hex : 1+2*s ≤ L*(k-1)+3*k := by
      rw [Nat.add_mul] at lo
      rw [Nat.mul_sub,mul_one]
      omega
    calc
      _ = Q * p^(1+2*s) := by rw [pow_add,pow_one]; ring
      _ ≤ Q * p^(L*(k-1)+3*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hex)
      _ = Q * (p^L)^(k-1) * p^(3*k) := by rw [pow_add,pow_mul,mul_assoc]
      _ ≤ Q * Q^(k-1) * p^(3*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ _))
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hk]
  have ex : ∃ j : ℕ, (p*Q)*p^(2*s) ≤ Q^j*p^(3*j) := ⟨k,bound⟩
  have hmin : Nat.find ex ≤ k := Nat.find_min' ex bound
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ hj => Nat.find_min' ex hj,hmin,
    by omega,by omega⟩

/-- Any affine progression with unit step hits the requested residue. -/
theorem affine (hm : 0 < m) (hc : m.Coprime C) (a r : ℕ) :
    ∃ u < m, a + C*u ≡ r [MOD m] := by
  let f : Fin m → Fin m := fun z => ⟨(a+C*z.val)%m, Nat.mod_lt _ hm⟩
  have hi : Function.Injective f := by
    intro z w he
    have he' : a+C*z.val ≡ a+C*w.val [MOD m] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a he')).eq_of_lt_of_lt z.isLt w.isLt)
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨r%m,Nat.mod_lt _ hm⟩
  exact ⟨z.val,z.isLt,congrArg Fin.val hz⟩

theorem fit (hp : 0 < p) (hq : 0 < Q) (hd : 3*δ ≤ s)
    (hb : (p*Q)*p^(2*s) ≤ Q^δ*p^(3*δ))
    (he : e < p^(3*s-3*δ)) (hu : u < p*Q-1) :
    e + p^(3*s-3*δ)*u < p^s*Q^δ ∧
    Q^(s-δ)*(e + p^(3*s-3*δ)*u) < (p*Q)^s := by
  have hf : e + p^(3*s-3*δ)*u < p^s*Q^δ := by
    calc
      _ < p^(3*s-3*δ)*(u+1) := by rw [mul_add,mul_one,add_comm]; exact Nat.add_lt_add_left he _
      _ ≤ p^(3*s-3*δ)*(p*Q) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ p^s*Q^δ := by
        apply Nat.le_of_mul_le_mul_left _ (pow_pos hp (3*δ))
        rw [← mul_assoc, ← pow_add, show 3*δ+(3*s-3*δ) = s+2*s by omega, pow_add]
        convert Nat.mul_le_mul_left (p^s) hb using 1 <;> ring
  refine ⟨hf,?_⟩
  convert Nat.mul_lt_mul_of_pos_left hf (pow_pos hq (s-δ)) using 1
  rw [mul_pow, mul_left_comm, ← pow_add,Nat.sub_add_cancel (by omega)]

theorem complete (hp : 0 < p) (hq : 0 < Q) (hb' : 1 < p*Q)
    (hd : 3*δ ≤ s) (hb : (p*Q)*p^(2*s) ≤ Q^δ*p^(3*δ))
    (he : e < p^(3*s-3*δ)) (r : ℕ) :
    ∃ u < p*Q-1, let η := e + p^(3*s-3*δ)*u;
                   η ≡ e [MOD p^(2*s+(s-3*δ))] ∧
                   Q^(s-δ)*η ≡ r [MOD p*Q-1] ∧ η < p^s*Q^δ ∧ Q^(s-δ)*η < (p*Q)^s := by
  have hc : (p*Q-1).Coprime (p*Q) :=
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ p*Q)).mpr (Nat.coprime_one_right _)).symm
  have co := ((hc.of_dvd_right (dvd_mul_left Q p)).pow_right (s-δ)).mul_right
    ((hc.of_dvd_right (dvd_mul_right p Q)).pow_right (3*s-3*δ))
  obtain ⟨u,hu,hr⟩ := affine (by omega) co (Q^(s-δ)*e) r
  refine ⟨u,hu,?_,?_,fit hp hq hd hb he hu⟩
  · rw [Nat.add_modEq_left_iff,show 2*s+(s-3*δ) = 3*s-3*δ by omega]
    exact dvd_mul_right _ _
  · rw [mul_add,← mul_assoc]
    exact hr

end Lumen.Deep
