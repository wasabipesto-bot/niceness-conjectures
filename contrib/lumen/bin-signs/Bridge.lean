import Offsets
import Original

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators
open Lumen.Energy

variable {p R r m c a₀ k : ℕ} [NeZero p] [NeZero R]

def low (p R r m c : ℕ) [NeZero p] [NeZero R] (y : ℕ) :=
  digits (p*R) r (rep p R (r+m) c 2 y % (p*R)^r) (rep p R (r+m) c 3 y % (p*R)^r)

def high (p R m : ℕ) [NeZero p] [NeZero R] (w : Words p R m) :=
  digits (p*R) m w.1.val w.2.val

omit [NeZero p] [NeZero R] in
theorem low_mod (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (y e : ℕ) :
    rep p R (r+m) c e (y % p^r) ≡ rep p R (r+m) c e y [MOD (p*R)^r] := by
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  have hd (t : ℕ) : R^r ∣ rep p R (r+m) c e t :=
    dvd_mul_of_dvd_left (pow_dvd_pow R (by omega : r ≤ r+m)) _
  have he : y % p^r ≡ y [MOD p^r] := Nat.mod_mod _ _
  have hn := pow_dvd_pow p (by omega : r ≤ r+m)
  exact ⟨((spec hi e _).of_dvd hn).trans
    ((he.pow e).trans ((spec hi e _).of_dvd hn).symm),
    (Nat.modEq_zero_iff_dvd.mpr (hd _)).trans (Nat.modEq_zero_iff_dvd.mpr (hd _)).symm⟩

theorem consistent (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)]) (y : ℕ) :
    low p R r m c (y % p^r) = low p R r m c y := by
  unfold low
  rw [show rep p R (r+m) c 2 (y % p^r) % (p*R)^r =
    rep p R (r+m) c 2 y % (p*R)^r from low_mod hc hi y 2,
    show rep p R (r+m) c 3 (y % p^r) % (p*R)^r =
    rep p R (r+m) c 3 y % (p*R)^r from low_mod hc hi y 3]

abbrev Draw (p m k : ℕ) := Fin (p^(m-k)) × Fin (p^(m-k))

def step (p R m k : ℕ) (w : Words p R m) (j : Draw p m k) :=
  w + (offsetStep p R m k j.1, offsetStep p R m k j.2)

def delta (p R r m k c a₀ : ℕ) [NeZero p] [NeZero R] (U : Finset (Fin (p*R))) : ℂ :=
  𝔼 h : Fin (p^(r+m-1)),
    let y := a₀ + p*h.val
    let w := words p R r m c y
    let a := low p R r m c y
    (paired p R U a (high p R m w) : ℂ) -
      𝔼 j : Draw p m k, (paired p R U a (high p R m (step p R m k w j)) : ℂ)

theorem compose (hc : p.Coprime R) (hi : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (U : Finset (Fin (p*R))) {E : ℕ} {ε : ℝ}
    (h : ∀ (g : ℕ → ℂ) (_ : ∀ x, ‖g x‖ ≤ 1) (f : Words p R m → ℂ) (_ : ∀ w, ‖f w‖ ≤ 1),
      ‖original p R r m k c a₀ g f‖^E ≤ ε) :
    ‖delta p R r m k c a₀ U‖^E ≤ (100^(r+m))^E * ε := by
  let y (t : Fin (p^(r+m-1))) := a₀ + p*t.val
  let x (t : Fin (p^(r+m-1))) := y t % p^r
  let w (t : Fin (p^(r+m-1))) := words p R r m c (y t)
  let z (t : Fin (p^(r+m-1))) := step p R m k (w t)
  have ht : Tests x w z E ε := by
    intro g f hg hf
    simpa only [Draw, ← univ_product_univ, expect_product, x, z, w, y, step, original, redraw]
      using h g hg f hf
  have hh := fixedSet U (low p R r m c) (high p R m) x w z ht
  simpa only [x, z, w, y, consistent hc hi, delta] using hh

theorem weighted400 {i l : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hl : 1 ≤ l) (hl' : l ≤ 801) (hd : 160900 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Fin (p*R))) :
    ‖delta p R (i-(i/100)) (i/100) ((i/100)-l) c a₀ U‖^400 ≤
      (100^i)^400 * (1 / (p : ℝ)^i) := by
  have he : i-(i/100)+(i/100) = i := by omega
  have hinv : R^(i-(i/100)+(i/100))*c ≡ 1 [MOD p^(i-(i/100)+(i/100))] := by rwa [he]
  have h := compose hc hinv U (rate400 hp hp' ha ha' hc hR hl hl' hd hi)
  rwa [he] at h

theorem weighted4000 {i l : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^9)
    (hl : 1 ≤ l) (hl' : l ≤ 1130) (hd : 2267000 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Fin (p*R))) :
    ‖delta p R (i-(i/1000)) (i/1000) ((i/1000)-l) c a₀ U‖^4000 ≤
      (100^i)^4000 * (1 / (p : ℝ)^i) := by
  have he : i-(i/1000)+(i/1000) = i := by omega
  have hinv : R^(i-(i/1000)+(i/1000))*c ≡ 1 [MOD p^(i-(i/1000)+(i/1000))] := by rwa [he]
  have h := compose hc hinv U (rate4000 hp hp' ha ha' hc hR hl hl' hd hi)
  rwa [he] at h

theorem weightedA {i l A : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hm : m = i / (100*(A+1))) (hl : 1 ≤ l) (hd : 2*l+7 ≤ m)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Fin (p*R))) :
    ‖delta p R (i-m) m (m-l) c a₀ U‖^(400*(A+1)) ≤
      (100^i)^(400*(A+1)) * (1 / (p : ℝ)^i) := by
  have hle : m ≤ i := by rw [hm]; exact Nat.div_le_self _ _
  have he : i-m+m = i := by omega
  have hinv : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [he]
  have h := compose hc hinv U (rateA hp hp' ha ha' hc hR hm hl hd hi)
  rwa [he] at h

omit [NeZero p] in
/-- An explicit sufficient threshold for the fixed-set test alone.
    N = 1 for O or R1, N = 10 for R2, N = A+1 for the variable range. -/
theorem absorb {N i : ℕ} {z : ℂ} (hp : 0 < p) (hsize : 100^(2000*N) ≤ p^3)
    (h : ‖z‖^(400*N) ≤ (100^i)^(400*N) * (1 / (p : ℝ)^i)) :
    ‖z‖^(1000*N) ≤ 1 / (p : ℝ)^i := by
  have he : (100:ℝ)^(2000*N) ≤ (p:ℝ)^3 := by exact_mod_cast hsize
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, show 1000*N*2 = 400*N*5 by omega, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 5).trans ?_
  have hv : (((100:ℝ)^i)^(400*N))^5 ≤ ((p:ℝ)^i)^3 := by
    rw [← pow_mul, show 400*N*5 = 2000*N by omega, ← pow_mul, mul_comm i,
      pow_mul, ← pow_mul (p:ℝ) i, mul_comm i, pow_mul (p:ℝ) 3 i]
    exact pow_le_pow_left₀ (by positivity) he i
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end Lumen.Bins
end
