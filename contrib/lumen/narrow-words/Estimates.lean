import Packing

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

/-- Bind all rounding to the size of the original, unfiltered word class. -/
theorem mass {T M : ℕ} (a : ℕ) (hm : 0 < M) (ht : 2*M ≤ T) :
    T ≤ 2 * #(band T M a) * M := by
  have h := (rounding T M a hm).2
  rw [add_mul, one_mul] at h
  rw [mul_assoc]
  omega

theorem split_bound {T M : ℕ} (hm : 0 < M) (ht : M ≤ T) :
    ∃ L : ℕ, T ≤ L*M ∧ L*M ≤ 2*T := by
  refine ⟨T/M+1, ((Nat.div_lt_iff_lt_mul hm).mp (by omega)).le, ?_⟩
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self T M
  omega

theorem low_count {p R M T a j : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hm : 0 < M) (hc : M.Coprime p) (hd : R^j ∣ M)
    (ht : M*p^(j+1) ≤ T) (ht' : 2*M ≤ T) (hs : S ⊆ band T M a)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD (p*R)^j] →
      digit (p*R) j x = digit (p*R) j y) :
    #S * p ≤ 4 * #(band T M a) := by
  obtain ⟨L,hL,hl⟩ := split_bound (by positivity) ht
  have h := early hp hm hc hd hL hs hf
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ p^j * L * p * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = L*(M*p^(j+1)) := by ring
    _ ≤ 2*T := hl
    _ ≤ 2*(2 * #(band T M a) * M) := Nat.mul_le_mul_left _ (mass a hm ht')
    _ = _ := by ring

theorem top_count {b M U n a j : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (hm : 0 < M) (hu : 0 < U) (hc : M.Coprime U) (hj : j < n)
    (ht : M*U ≤ b^j) (ht' : 2*M ≤ b^n) (hs : S ⊆ band (b^n) M a)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x%U = y%U → x / b^(j+1) = y / b^(j+1) →
      digit b j x = digit b j y) :
    #S * b ≤ 4 * #(band (b^n) M a) := by
  obtain ⟨L,hL,hl⟩ := split_bound (by positivity) ht
  have h := high hb hm hu hc hj hL hs hf
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ U * (b^(n-(j+1))*L)*b*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = b^(n-(j+1))*b*(L*(M*U)) := by ring
    _ ≤ b^(n-(j+1))*b*(2*b^j) := Nat.mul_le_mul_left _ hl
    _ = 2*(b^(n-(j+1))*b^(j+1)) := by ring
    _ = 2*b^n := by rw [← pow_add, Nat.sub_add_cancel hj]
    _ ≤ 2*(2 * #(band (b^n) M a) * M) := Nat.mul_le_mul_left _ (mass a hm ht')
    _ = _ := by ring

/-- Exact ordinary exposure bound, with no scale assumptions. -/
theorem ordinary_count {p R n a j : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hr : 0 < R) (hc : R.Coprime p) (hj : j < n)
    (hs : S ⊆ words p R n 1 a)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD (p*R)^j] →
      digit (p*R) j x = digit (p*R) j y) :
    #S * p ≤ #(words p R n 1 a) := by
  have ht : (p*R)^n ≤ p^(n-(j+1)) * (R^n * 1 * p^(j+1)) := by
    rw [mul_pow, mul_one, mul_comm (R^n), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have h := early hp (by positivity) (by simpa using hc.pow_left n : (R^n*1).Coprime p)
    (by simpa using pow_dvd_pow R hj.le : R^j ∣ R^n*1) ht hs hf
  rw [ordinary _ _ _ _ hr]
  apply (Nat.mul_le_mul_right p h).trans
  rw [mul_comm (p^j), mul_assoc, ← pow_succ, ← pow_add, Nat.sub_add_cancel hj]

/-- k is the final window and t the larger window, counted from the top. -/
structure Windows (p R n k t : ℕ) : Prop where
  enough : 2*(R^n*R) ≤ (p*R)^n
  low : R^n*R*p^(n-k) ≤ (p*R)^n
  top : R^n*R ≤ (p*R)^(n-t)
  cross : R^n*R*p^(n-t) ≤ (p*R)^(n-k)

theorem scale {p R A n s d : ℕ} (hp : 0 < p) (ha : R ≤ p^A)
    (hs : s ≤ n) (he : A*(s+1)+d ≤ n-s) :
    R^n*R*p^d ≤ (p*R)^(n-s) := by
  calc
    _ = R^(n-s) * (R^(s+1)*p^d) := by
      rw [← mul_assoc, ← pow_add, show n-s+(s+1) = n+1 by omega, pow_succ]
    _ ≤ R^(n-s) * ((p^A)^(s+1)*p^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
    _ ≤ R^(n-s) * p^(n-s) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp he)
    _ = _ := by rw [mul_pow, mul_comm]

theorem windows_of {p R A n k t : ℕ} (hp : 2 ≤ p) (ha : R ≤ p^A)
    (hk : A ≤ k) (ht : (A+1)*k + A ≤ t) (hn : (A+1)*t + A ≤ n)
    (hkn : k < n) : Windows p R n k t := by
  have hp' : 0 < p := by omega
  rw [add_mul,one_mul] at ht hn
  refine ⟨?_,?_,?_,?_⟩
  · have h := scale (n := n) (s := 0) (d := 1) hp' ha (by omega) (by simp; omega)
    simpa [mul_comm 2] using (Nat.mul_le_mul_left (R^n*R) (by simpa : 2 ≤ p^1)).trans h
  · exact scale (s := 0) hp' ha (by omega) (by simp; omega)
  · simpa using scale (n := n) (s := t) (d := 0) hp' ha (by omega) (by rw [mul_add]; omega)
  · exact scale hp' ha hkn.le (by rw [mul_add]; omega)

theorem fixed_windows {p R : ℕ} (hp : 2 ≤ p) (ha : R ≤ p^8) : Windows p R 800 8 80 :=
  windows_of hp ha (by decide) (by decide) (by decide) (by decide)

theorem growing_windows {p R A : ℕ} (hp : 2 ≤ p) (ha : R ≤ p^A) :
    let k := A+1
    let t := (A+1)*k + A+2
    let n := (A+1)*t + A+10
    Windows p R n k t := by
  intro k t n
  apply windows_of hp ha
  · unfold k; omega
  · unfold t; omega
  · unfold n; omega
  · unfold n k
    omega

end Lumen.Narrow
