import Ranges

/- Contributor: Lumen, model GPT-6
   Relate both finite averages to the original statement of §3.2. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

variable {p R r m k a₀ c : ℕ}

def offsetStep (p R m k j : ℕ) : ZMod ((p*R)^m) :=
  ↑((p*R)^k*R^(m-k)*j)

def redraw (p R m k : ℕ) [NeZero p] (f : Words p R m → ℂ) (w : Words p R m) :=
  𝔼 a : Fin (p^(m-k)), 𝔼 b : Fin (p^(m-k)),
    f (w + (offsetStep p R m k a, offsetStep p R m k b))

variable [NeZero p]

omit [NeZero p] in
theorem shift_nat (hk : k ≤ m) (j : ℕ) :
    embed p R m ((p : RingP p m)^k * (j : RingP p m)) = offsetStep p R m k j := by
  rw [← Nat.cast_pow, ← Nat.cast_mul, embed_nat]
  unfold offsetStep
  rw [mul_pow p R k, mul_assoc (p^k), ← pow_add, Nat.add_sub_of_le hk]
  push_cast
  ring

omit [NeZero p] in
theorem period (hk : k ≤ m) (a b : ℕ) :
    offsetStep p R m k (a+p^(m-k)*b) = offsetStep p R m k a := by
  have he : (p*R)^k*R^(m-k)*p^(m-k) = (p*R)^m := by
    rw [mul_assoc, mul_comm (R^(m-k)), ← mul_pow, ← pow_add, Nat.add_sub_of_le hk]
  unfold offsetStep
  rw [mul_add, ← mul_assoc, he, Nat.cast_add, Nat.cast_mul ((p*R)^m) b, ZMod.natCast_self,
    zero_mul, add_zero]

theorem shift_mean (hk : k ≤ m) (g : ZMod ((p*R)^m) → ℂ) :
    (𝔼 z : RingP p m, g (embed p R m ((p : RingP p m)^k*z))) =
      𝔼 a : Fin (p^(m-k)), g (offsetStep p R m k a) := by
  calc
    _ = 𝔼 z : RingP p m, g (offsetStep p R m k z.val) := by
      apply expect_congr rfl
      intro z _
      rw [← shift_nat hk, ZMod.natCast_zmod_val]
    _ = 𝔼 j : Fin (p^m), g (offsetStep p R m k j) :=
      units (fun j => g (offsetStep p R m k j))
    _ = _ := by
      rw [← radix (A := p^(m-k)) (B := p^k) (by rw [← pow_add, Nat.sub_add_cancel hk])
        (Nat.pow_pos (NeZero.pos p)) (fun j => g (offsetStep p R m k j))]
      simp only [period hk, Fintype.expect_const]

theorem refresh_exact (hk : k ≤ m) (f : Words p R m → ℂ) (w : Words p R m) :
    avg (refresh p R m k) f w = redraw p R m k f w := by
  unfold avg redraw
  rw [← univ_product_univ, expect_product]
  refine (shift_mean hk (fun x => 𝔼 z : RingP p m,
    f (w + (x, embed p R m ((p : RingP p m)^k*z))))).trans ?_
  apply expect_congr rfl
  intro j _
  exact shift_mean hk (fun x => f (w + (offsetStep p R m k j,x)))

def original (p R r m k c a₀ : ℕ) [NeZero p] (G : ℕ → ℂ) (f : Words p R m → ℂ) :=
  𝔼 h : Fin (p^(r+m-1)),
    let y := a₀ + p*h.val
    let w := words p R r m c y
    G (y % p^r) * (f w - redraw p R m k f w)

omit [NeZero p] in
theorem pack {i j A B : ℕ} (hi : i < A) (hj : j < B) : i + A*j < A*B := by
  have he := Nat.mul_le_mul_left A (show j+1 ≤ B from hj)
  rw [mul_add, mul_one] at he
  omega

theorem reorder (hr : m ≤ r) (hk : k < m) (a₀ : ℕ) (F : ℕ → ℂ) :
    (𝔼 h : Fin (p^(r+m-1)), F (a₀ + p*h.val)) =
    𝔼 v : Fin (p^(m-k-1)), 𝔼 i : Fin (p^k), 𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p m,
      F (root p k a₀ v i + p^m*t.val + p^r*z.val) := by
  have hp := NeZero.pos p
  have h1 (y : ℕ) :
      (𝔼 t : Fin (p^(r-m)), 𝔼 z : RingP p m, F (y+p^m*t.val+p^r*z.val)) =
      𝔼 j : Fin (p^r), F (y+p^m*j.val) := by
    rw [← radix (A := p^(r-m)) (B := p^m) (by rw [← pow_add, Nat.sub_add_cancel hr])
        (Nat.pow_pos hp) (fun j => F (y+p^m*j))]
    apply expect_congr rfl
    intro t _
    rw [units (fun z => F (y+p^m*t.val+p^r*z))]
    apply expect_congr rfl
    intro z _
    rw [mul_add (p^m), ← mul_assoc (p^m), ← pow_add, Nat.add_sub_of_le hr, add_assoc]
  simp_rw [h1]
  rw [← radix (A := p^(m-1)) (B := p^r) (by rw [← pow_add]; congr 1; omega)
    (Nat.pow_pos hp) (fun j => F (a₀+p*j))]
  rw [← radix (A := p^k) (B := p^(m-k-1)) (by rw [← pow_add]; congr 1; omega)
    (Nat.pow_pos hp) (fun i => 𝔼 j : Fin (p^r), F (a₀+p*(i+p^(m-1)*j.val))), expect_comm]
  apply expect_congr rfl
  intro v _
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro t _
  unfold root
  rw [mul_add, ← mul_assoc p (p^(m-1)), ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m),
    add_assoc]

variable [NeZero R]

theorem alignment (hr : m ≤ r) (hk : k < m) (ha : a₀ < p)
    (G : ℕ → ℂ) (f : Words p R m → ℂ) :
    original p R r m k c a₀ G f = correl p R r m k c a₀ G f := by
  unfold original correl
  rw [reorder (k := k) (m := m) (r := r) hr hk a₀ (fun y =>
    G (y % p^r) * (f (words p R r m c y) - redraw p R m k f (words p R r m c y)))]
  apply expect_congr rfl
  intro v _
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro t _
  apply expect_congr rfl
  intro z _
  have hx : root p k a₀ v i + p^m*t.val < p^r := by
    have hh := pack i.isLt v.isLt
    rw [← pow_add, show k+(m-k-1) = m-1 by omega] at hh
    have hh' := pack ha hh
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh'
    have hx' := pack hh' t.isLt
    rw [← pow_add, Nat.add_sub_of_le hr] at hx'
    exact hx'
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, residual, Pi.sub_apply,
    refresh_exact hk.le, sample]

variable {i l : ℕ}

/-- C4.36 and the first range extension, including n = 800, h = 801. -/
theorem rate400 (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hl : 1 ≤ l) (hl' : l ≤ 801) (hd : 160900 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R (i/100) → ℂ)
    (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖original p R (i-i/100) (i/100) (i/100-l) c a₀ G f‖^400 ≤ 1 / (p : ℝ)^i := by
  have he : i-i/100+i/100 = i := by omega
  rw [alignment (by omega) (by omega) ha']
  have hh := first_range (k := i/100-l) (m := i/100) (r := i-i/100) (c := c)
    hp hp' ha hc hR (by omega) (by omega) (by omega) (by omega) (by rwa [he]) G hG f hf
  rwa [he] at hh

/-- C4.37 §2.1 at A = 9, including n = 1129, h = 1130. -/
theorem rate4000 (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^9)
    (hl : 1 ≤ l) (hl' : l ≤ 1130) (hd : 2267000 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R (i/1000) → ℂ)
    (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖original p R (i-i/1000) (i/1000) (i/1000-l) c a₀ G f‖^4000 ≤ 1 / (p : ℝ)^i := by
  have he : i-i/1000+i/1000 = i := by omega
  rw [alignment (by omega) (by omega) ha']
  have hh := second_range (k := i/1000-l) (m := i/1000) (r := i-i/1000) (c := c)
    hp hp' ha hc hR (by omega) (by omega) (by omega) (by omega) (by rwa [he]) G hG f hf
  rwa [he] at hh

/-- A may be chosen anew at each depth. The hypotheses include all floor losses. -/
theorem rateA {A : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p) (ha' : a₀ < p)
    (hc : p.Coprime R) (hR : R ≤ p^A) (hm : m = i / (100*(A+1)))
    (hl : 1 ≤ l) (hd : 2*l+7 ≤ m) (hi : R^i*c ≡ 1 [MOD p^i])
    (G : ℕ → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (f : Words p R m → ℂ)
    (hf : ∀ w, ‖f w‖ ≤ 1) :
    ‖original p R (i-m) m (m-l) c a₀ G f‖^(400*(A+1)) ≤ 1 / (p : ℝ)^i := by
  let N := 100*(A+1)
  have hlo : N*m ≤ i := by rw [hm]; exact Nat.mul_div_le i N
  have hhi : i < N*(m+1) := by rw [hm]; exact Nat.lt_mul_div_succ i (by unfold N; omega)
  have hv : 100*m ≤ N*m := Nat.mul_le_mul_right _ (by unfold N; omega)
  have he : i-m+m = i := by omega
  have hb := wide_budget (r := i-m) (m := m) (k := m-l) hp.pos hR
    (by rw [he]; exact hlo) (by omega)
  have ht : i ≤ (m-l-3)*(2*N) := by
    rw [← mul_assoc, mul_comm _ N]
    exact hhi.le.trans (Nat.mul_le_mul_left N (by omega))
  rw [alignment (by omega) (by omega) ha', show 400*(A+1) = 4*N by unfold N; omega]
  have hx : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [he]
  exact decay hp' (projection_bound hp (by omega) ha hc (by omega) (by omega)
    hx hb G hG f hf) (by omega) ht

/-- The full §3.1 exponent for the shorter words in C4.37 §2.1.
    This controls the sum of absolute errors, for every unit residue a. -/
theorem wide_error {A a : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (ha : a.Coprime p)
    (hc : c.Coprime p) (hR : R ≤ p^A) (hm : 0 < m) (h : 100*(A+1)*m ≤ r+m) :
    (error (fun (t : Fin (p^(r-m))) (z : RingP p m) =>
      words p R r m c (a+p^m*t.val+p^r*z.val)))^20 ≤ 1 / (p : ℝ)^(r+m) := by
  let q := (r+m+19)/20
  have hu : m ≤ (A+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc] at h
  have hb : (p*R)^m * p^(q+2) ≤ p^(((r+m)/2-m)/5) := by
    have hv : p*R ≤ p^(A+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hR
    refine (Nat.mul_le_mul_right (p^(q+2)) (Nat.pow_le_pow_left hv m)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by unfold q; omega)
  have hw := word_error hp (by omega) hm (by omega) hc ha hb
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h22 : (22 : ℝ) ≤ (p : ℝ)^2 := by
    have hv : (5 : ℝ) ≤ p := by exact_mod_cast hp'
    exact (by norm_num : (22:ℝ) ≤ 5^2).trans (pow_le_pow_left₀ (by norm_num) hv 2)
  have hq : 22 / (p : ℝ)^(q+2) ≤ 1 / (p : ℝ)^q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm (22:ℝ)]
    exact mul_le_mul_of_nonneg_left h22 (by positivity)
  refine (pow_le_pow_left₀ (by unfold error; positivity) (hw.trans hq) 20).trans ?_
  rw [div_pow, one_pow, ← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ hp₁ (by unfold q; omega))

end Lumen.Energy
end
