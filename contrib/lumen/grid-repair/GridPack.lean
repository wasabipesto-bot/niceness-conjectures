import GridSizes

/- Contributor: Lumen, model GPT-6
   Issue 189. Adapted from pack and applyPack in ../lean-windows.
   The actual width W may be strictly smaller than the window modulus B.
   It is W that bounds the rank gaps. The secant test still uses B. -/
namespace Lumen.Grid
open Lumen.Windows

private theorem packWidth {q B A L C W : ℤ} (hW : W ≤ B) (hq : 0 < q) (ha : 0 < A)
    (p n : ℕ) (hp : 0 < p) (hn : 54*p < n)
    (hpq : 2*q < A*(p:ℤ)^2)
    (cube : ∀ δ : ℤ, 0 ≤ δ → 9*(p:ℤ)*δ ≤ W → A*δ^3 ≤ 2*q*B)
    (F : ℕ → Point q B A L C)
    (span : (F (54*p)).x - (F 0).x ≤ W)
    (inc : ∀ i j, i ≤ j → j < n → (F i).x + ↑(j-i) ≤ (F j).x) : False := by
  let y := fun i => (F i).x
  have lt (i j : ℕ) (h : i < j) (hj : j < n) : y i < y j := by
    dsimp [y]
    have := inc i j h.le hj
    omega
  have le (i j : ℕ) (h : i ≤ j) (hj : j < n) : y i ≤ y j := by
    dsimp [y]
    have := inc i j h hj
    omega
  obtain ⟨k, hk, hs⟩ := gap (fun i => y (i*(6*p))) 9 (by decide)
  let r := k*(6*p)
  have hr : r+6*p ≤ 54*p := by
    have := Nat.mul_le_mul_right (6*p) (show k+1 ≤ 9 from hk)
    rw [Nat.add_mul, one_mul, ← Nat.mul_assoc 9 6 p] at this
    exact this
  rw [Nat.add_mul, one_mul, ← Nat.mul_assoc 9 6 p, Nat.zero_mul] at hs
  have hs' : 9*(y (r+6*p)-y r) ≤ W := by
    apply le_trans _ span
    push_cast at hs
    exact hs
  have small (a : ℕ) (al : r ≤ a) (ar : a ≤ r+4*p) :
      ∃ i, a ≤ i ∧ i+2 ≤ a+2*p ∧ A*(y (i+2)-y i)^3 ≤ 2*q*B := by
    obtain ⟨i, hi, h⟩ := gap (fun j => y (a+2*j)) p hp
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mul_zero, Nat.add_zero a] at h
    refine ⟨a+2*i, by omega, by omega, cube _ ?_ ?_⟩
    · exact sub_nonneg.mpr (lt _ _ (by omega) (by omega)).le
    · have yl : y r ≤ y a := by
        have := inc r a al (by omega)
        dsimp [y]; omega
      have yr : y (a+2*p) ≤ y (r+6*p) := by
        have := inc (a+2*p) (r+6*p) (by omega) (by omega)
        dsimp [y]; omega
      linarith only [hs', h, yl, yr]
  obtain ⟨i, il, ir, hi⟩ := small r le_rfl (by omega)
  obtain ⟨j, jl, jr, hj⟩ := small (r+4*p) (by omega) le_rfl
  apply Point.exclude hq ha p (by positivity) hpq
    (F i) (F (i+1)) (F (i+2)) (F (r+2*p)) (F (r+3*p)) (F (r+4*p))
    (F j) (F (j+1)) (F (j+2)) _ _ _ _ _ _ _ _ _ hi hj
  · exact lt _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · exact le _ _ (by omega) (by omega)
  · simpa only [show r+3*p-(r+2*p) = p by omega] using
      inc (r+2*p) (r+3*p) (by omega) (by omega)
  · simpa only [show r+4*p-(r+3*p) = p by omega] using
      inc (r+3*p) (r+4*p) (by omega) (by omega)
  · exact le _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · exact lt _ _ (by omega) (by omega)
  · have l := inc r i il (by omega)
    have u := inc (j+2) (r+6*p) (by omega) (by omega)
    dsimp [y] at hs'
    omega

private theorem applyWidth {q B A L C W : ℤ} (hW : W ≤ B) (hq : 0 < q) (ha : 0 < A)
    (p : ℕ) (Y : Finset ℕ) (hy : ∀ y ∈ Y, (y:ℤ) ≤ W) (hp : 0 < p)
    (hn : 54*p < Y.card) (hpq : 2*q < A*(p:ℤ)^2)
    (cube : ∀ δ : ℤ, 0 ≤ δ → 9*(p:ℤ)*δ ≤ W → A*δ^3 ≤ 2*q*B)
    (pts : ∀ y ∈ Y, ∃ P : Point q B A L C, P.x = (y:ℤ)) : False := by
  have aux (i : ℕ) : ∃ P : Point q B A L C, i < Y.card → P.x = (rank Y i:ℤ) := by
    by_cases h : i < Y.card
    · obtain ⟨P, hP⟩ := pts _ (rankMem Y h)
      exact ⟨P, fun _ => hP⟩
    · obtain ⟨P, _⟩ := pts _ (rankMem Y hn)
      exact ⟨P, fun hi => (h hi).elim⟩
  let F := fun i => (aux i).choose
  have hf (i : ℕ) (h : i < Y.card) : (F i).x = (rank Y i:ℤ) := (aux i).choose_spec h
  apply packWidth hW hq ha p Y.card hp hn hpq cube F
  · rw [hf _ hn, hf 0 (by omega)]
    have := hy _ (rankMem Y hn)
    omega
  · intro i j ij jn
    rw [hf _ (ij.trans_lt jn), hf _ jn]
    exact rankGap Y i j ij jn

private theorem recenter {q B a L C y₀ V w : ℤ} (P : Point q B a L C)
    (hp : P.x = y₀+V*w) :
    ∃ P' : Point q B (a*V^2) (2*a*y₀*V+L*V) (a*y₀^2+L*y₀+C), P'.x = w := by
  refine ⟨⟨w,P.z,?_,?_⟩,rfl⟩
  · have hl := P.lo
    rw [hp] at hl
    linarith only [hl]
  · have hu := P.hi
    rw [hp] at hu
    linarith only [hu]

theorem progression {b M K V W : ℕ} (X Y : Finset ℕ) (y₀ : ℕ)
    (hx : ∀ x ∈ X, x < b^3) (hy : ∀ w ∈ Y, w ≤ W)
    (eq : ∀ x ∈ X, ∀ u ∈ X, ∀ w ∈ Y,
      window b (b^2) x (y₀+V*w) = window b (b^2) u (y₀+V*w))
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hk : 0 < K) (hK : K^6 ≤ b)
    (hm : X.card^6 ≤ b^10*M^3) (big : 1000^3*b^7 < (X.card*Y.card)^3)
    (hV : M ≤ V) (hv : V*W ≤ b^2) (hw : M*W ≤ b*K)
    (hm2 : 3 ≤ X.card) (hn : 55 ≤ Y.card) : False := by
  obtain ⟨k,p,hk0,hkm,hp,hpn,hnp,hs,hl⟩ :=
    scales hb hM hk hK hm big hV hv hw hm2 hn
  obtain ⟨x, hx', u, hu, hd, hmd⟩ :=
    pair X ((b:ℤ)^3) (fun x h => by exact_mod_cast (hx x h).le) k hk0 hkm
  have hb' : 0 < (b:ℤ) := by omega
  have hv' : 0 < (V:ℤ) := by omega
  have hw' : (W:ℤ) ≤ (b:ℤ)^2 := by
    exact_mod_cast (Nat.le_mul_of_pos_left W (show 0 < V by omega)).trans hv
  have hn' : 0 < (Y.card:ℤ) := by omega
  have hn'' : (Y.card:ℤ) ≤ 108*(p:ℤ) := by exact_mod_cast hnp
  let a := 3*((u:ℤ)-x)*(V:ℤ)^2
  have ha : 0 < a := by
    have hd' : 0 < (u:ℤ)-x := by omega
    dsimp [a]; positivity
  have hc : 2*(b:ℤ)^3 < a*(p:ℤ)^2 := by
    apply curve (k:=(k:ℤ)) (by omega) V Y.card b hn' hn'' hv'
    · dsimp [a]
      exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (sq_nonneg _)
    · exact_mod_cast hs
  have hma : (X.card:ℤ)*a ≤ 6*k*(b:ℤ)^3*(V:ℤ)^2 := by
    dsimp [a]
    linarith only [mul_le_mul_of_nonneg_right hmd (sq_nonneg (V:ℤ))]
  have hcube := cube hb' (show 0 < (X.card:ℤ) by omega) hn' ha hn'' hma
    (w:=(W:ℤ)) (by exact_mod_cast hl)
  have pts (w : ℕ) (h : w ∈ Y) := pointExists (b:=b) (B:=b^2)
    (by omega) (by positivity) (eq x hx' u hu w h)
  push_cast at pts
  rw [show (b:ℤ)*b^2=(b:ℤ)^3 by ring] at pts
  exact applyWidth hw' (by positivity) ha p Y (fun w h => by exact_mod_cast hy w h)
    hp hpn hc hcube (fun w h => by
      obtain ⟨P,hP⟩ := pts w h
      exact recenter (y₀:=(y₀:ℤ)) (V:=(V:ℤ)) P hP)

end Lumen.Grid
