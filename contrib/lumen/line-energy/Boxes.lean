import Larger

/- Contributor: Lumen, model GPT-6
   Cover an actual hit by a short cyclic interval after any small translation. -/
noncomputable section
namespace Lumen.Energy
open Finset
open scoped BigOperators

def cell (N B t : ℕ) := B*(t%N)/N

def band (M D B d : ℕ) : Finset (ZMod M) :=
  (range (M/B+D+2)).image (fun j => (↑(d*M/B+j) : ZMod M))

theorem enlarge {B L M D t d : ℕ} [NeZero M] [NeZero D]
    (hb : 0 < B) (hl : 0 < L) (h : cell (L*M) B t = d) (a : ZMod D) :
    (↑(t/L) : ZMod M) + ↑a.val ∈ band M D B d := by
  let u := t%(L*M)
  let q := u/L
  have hm := NeZero.pos M
  have he : B*u/(L*M) = d := h
  have hu : d*M < (q+1)*B := by
    refine Nat.lt_of_mul_lt_mul_left (a := L) ?_
    calc
      _ = d*(L*M) := by ring
      _ ≤ B*u := by rw [← he]; exact Nat.div_mul_le_self _ _
      _ < B*(L*(q+1)) := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ u hl) hb
      _ = _ := by ring
  have hlo : d*M/B ≤ q := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hu)
  have hx : B*q < d*M+M := by
    refine Nat.lt_of_mul_lt_mul_left (a := L) ?_
    calc
      _ = B*(L*q) := by ring
      _ ≤ B*u := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ < L*M*(d+1) := by rw [← he]; exact Nat.lt_mul_div_succ _ (by positivity)
      _ = _ := by ring
  have hy : q < d*M/B + M/B + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    have hm₁ := Nat.lt_mul_div_succ (d*M) hb
    have hm₂ := Nat.lt_mul_div_succ M hb
    apply hx.trans
    convert Nat.add_lt_add hm₁ hm₂ using 1
    ring
  have hq : (↑(t/L) : ZMod M) = ↑q := by
    change _ = (↑(t%(L*M)/L) : ZMod M)
    rw [Nat.mod_mul_right_div_self, ← ZMod.val_natCast M (t/L), ZMod.natCast_zmod_val]
  apply mem_image.mpr
  refine ⟨q-d*M/B+a.val, mem_range.mpr (by have := a.val_lt; omega), ?_⟩
  rw [hq, ← Nat.cast_add, show d*M/B+(q-d*M/B+a.val) = q+a.val by omega]

def target (N B c y : ℕ) := (cell N B (c*y^2), cell N B (c*y^3))

def rectangle (M D B : ℕ) (u : ℕ × ℕ) :=
  band M D B u.1 ×ˢ band M D B u.2

def flag {W : Type} [DecidableEq W] (S : Finset W) (x : W) : ℂ :=
  if x ∈ S then 1 else 0

theorem means {W : Type} [DecidableEq W] [Fintype W] (S : Finset W) :
    (𝔼 w, flag S w).re = S.card / (Fintype.card W : ℝ) ∧
      (𝔼 w, ‖flag S w‖^2) = S.card / (Fintype.card W : ℝ) := by
  have he : (univ.filter fun w => w ∈ S) = S := by ext; simp
  have hh (w : W) : ‖flag S w‖^2 = (if w ∈ S then 1 else 0 : ℝ) := by
    by_cases h : w ∈ S <;> simp [flag, h]
  constructor
  · simp only [expect_eq_sum_div_card, flag, sum_boole, he, card_univ,
      Complex.div_natCast_re, Complex.natCast_re]
  · simp only [expect_eq_sum_div_card, hh, sum_boole, he, card_univ]

theorem area (M D B : ℕ) (u : ℕ × ℕ) :
    (rectangle M D B u).card ≤ (M/B+D+2)^2 := by
  have h (d : ℕ) : (band M D B d).card ≤ M/B+D+2 := by
    unfold band
    exact card_image_le.trans (le_of_eq (card_range _))
  rw [rectangle, card_product, sq]
  exact Nat.mul_le_mul (h _) (h _)

variable {p H K m r a c B : ℕ} [NeZero p]

theorem covered (hr : H ≤ r) (hb : 0 < B) (x c : ℕ) (z : RingP p H)
    (u : ℕ × ℕ) (j : Pair p K) :
    (if target (p^(r+H)) B c (x+p^r*z.val) = u then 1 else 0 : ℝ) ≤
      (flag (rectangle (p^H) (p^K) B u)
        (top p H r c x + small p H K j + raw p H c x z)).re := by
  rw [add_right_comm, ← high_line hr]
  split
  next he =>
    rw [← he]
    have hm : top p H r c (x+p^r*z.val) + small p H K j ∈
        rectangle (p^H) (p^K) B (target (p^(r+H)) B c (x+p^r*z.val)) := by
      rw [pow_add]
      exact mem_product.mpr ⟨enlarge hb (Nat.pow_pos (NeZero.pos p)) rfl j.1,
        enlarge hb (Nat.pow_pos (NeZero.pos p)) rfl j.2⟩
    simp [flag, hm]
  next =>
    unfold flag
    split <;> simp

def upper (p H K m B : ℕ) : ℝ :=
  let M := (p^H : ℕ)
  let D := (p^K : ℕ)
  let μ := ((M/B+D+2)^2 : ℕ) / (↑(M*M : ℕ) : ℝ)
  μ + Real.sqrt ((↑(M*M : ℕ) : ℝ) / ↑(D*D : ℕ) * (μ / ↑(p^(K-m) : ℕ)))

theorem box (hp : p.Prime) (hp' : 3 < p) (hm : 0 < m) (hk : m ≤ K)
    (hK : K ≤ H) (hr : H ≤ r) (hb : 0 < B) (hc : c.Coprime p) (ha : a.Coprime p)
    (v : ℕ) (u : ℕ × ℕ) :
    (𝔼 i : Fin (p^(K-m)), 𝔼 z : RingP p H,
      if target (p^(r+H)) B c (atRoot p m (K-m) a v i + p^r*z.val) = u
      then (1 : ℝ) else 0) ≤ upper p H K m B := by
  let S := rectangle (p^H) (p^K) B u
  let x := fun i : Fin (p^(K-m)) => atRoot p m (K-m) a v i
  let d := fun i => raw p H c (x i)
  let w := fun i => top p H r c (x i)
  let hit := fun i (z : RingP p H) =>
    if target (p^(r+H)) B c (x i + p^r*z.val) = u then (1 : ℝ) else 0
  obtain ⟨hd, hδ⟩ := transversal (p := p) hK
  have h := spread d (grid p H K) (larger_span hp hp' hm hk hc ha (v := v))
    (small p H K) hd hδ w (flag S) hit (fun i z j => covered hr hb (x i) c z u j)
  rw [(means S).1, (means S).2] at h
  simp only [Pair, RingP, Fintype.card_prod, ZMod.card, Fintype.card_fin] at h
  have he := Nat.cast_le (α := ℝ) |>.mpr (area (p^H) (p^K) B u)
  have hμ := div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ ↑(p^H*p^H : ℕ))
  refine h.trans (add_le_add hμ (Real.sqrt_le_sqrt ?_))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ (by positivity)) (by positivity)

end Lumen.Energy
