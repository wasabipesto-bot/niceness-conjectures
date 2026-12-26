import LumenRanks
import LumenScales

/- Contributor: Lumen, model GPT-6
   From (W*) to the size bound, issue 185. -/
namespace Lumen.Windows

def window (b B x y : ℕ) : ℕ := (x*B+y)^3 / (b*B^2) % B

private theorem split (v D B : ℕ) :
    v = v%D + D*(v/D%B) + D*B*(v/D/B) := by
  calc
    v = v%D + D*(v/D) := (Nat.mod_add_div v D).symm
    _ = v%D + D*(v/D%B+B*(v/D/B)) := by rw [Nat.mod_add_div (v/D) B]
    _ = _ := by ring

private theorem diff {b B x u y : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hw : window b B x y = window b B u y) :
    ∃ z : ℤ,
      let D := (b:ℤ)*B^2
      let E := ((u:ℤ)*B+y)^3 - ((x:ℤ)*B+y)^3 - D*B*z
      (-D) ≤ E ∧ E ≤ D := by
  let D := b*B^2
  let V := (u*B+y)^3
  let U := (x*B+y)^3
  change U/D%B = V/D%B at hw
  have hd : 0 < D := by dsimp [D]; positivity
  have h1 : (U:ℤ) = ↑(U%D) + (D:ℤ)*↑(V/D%B) + (D:ℤ)*B*↑(U/D/B) := by
    rw [← hw]
    exact_mod_cast split U D B
  have h2 : (V:ℤ) = ↑(V%D) + (D:ℤ)*↑(V/D%B) + (D:ℤ)*B*↑(V/D/B) := by
    exact_mod_cast split V D B
  have h3 : -(D:ℤ) ≤ (↑(V%D):ℤ) - ↑(U%D) ∧ (↑(V%D):ℤ) - ↑(U%D) ≤ D := by
    have := Nat.mod_lt V hd
    have := Nat.mod_lt U hd
    omega
  have he : (V:ℤ)-U-(D:ℤ)*B*((↑(V/D/B):ℤ)-↑(U/D/B)) = (↑(V%D):ℤ)-↑(U%D) := by
    linear_combination h2 - h1
  rw [← he] at h3
  refine ⟨(↑(V/D/B):ℤ)-↑(U/D/B), ?_⟩
  dsimp [D, V, U] at h3 ⊢
  exact h3

theorem pointExists {b B x u y : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hw : window b B x y = window b B u y) :
    ∃ P : Point ((b:ℤ)*B) B (3*((u:ℤ)-x)) (3*(B:ℤ)*((u:ℤ)^2-(x:ℤ)^2))
      ((B:ℤ)^2*((u:ℤ)^3-(x:ℤ)^3)), P.x = (y:ℤ) := by
  obtain ⟨z, hz⟩ := diff hb hB hw
  have hp : (0:ℤ) < B := by omega
  refine ⟨⟨y, z, ?_, ?_⟩, rfl⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hz.1]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hz.2]

private theorem applyPack {q B A L C : ℤ} (hq : 0 < q) (ha : 0 < A)
    (p : ℕ) (Y : Finset ℕ) (hy : ∀ y ∈ Y, (y:ℤ) ≤ B) (hp : 0 < p)
    (hn : 54*p < Y.card) (hpq : 2*q < A*(p:ℤ)^2)
    (cube : ∀ δ : ℤ, 0 ≤ δ → 9*(p:ℤ)*δ ≤ B → A*δ^3 ≤ 2*q*B)
    (pts : ∀ y ∈ Y, ∃ P : Point q B A L C, P.x = (y:ℤ)) : False := by
  have aux (i : ℕ) : ∃ P : Point q B A L C, i < Y.card → P.x = (rank Y i:ℤ) := by
    by_cases h : i < Y.card
    · obtain ⟨P, hP⟩ := pts _ (rankMem Y h)
      exact ⟨P, fun _ => hP⟩
    · obtain ⟨P, _⟩ := pts _ (rankMem Y hn)
      exact ⟨P, fun hi => (h hi).elim⟩
  let F := fun i => (aux i).choose
  have hf (i : ℕ) (h : i < Y.card) : (F i).x = (rank Y i:ℤ) := (aux i).choose_spec h
  apply pack hq ha p Y.card hp hn hpq cube F
  · rw [hf _ hn, hf 0 (by omega)]
    have := hy _ (rankMem Y hn)
    omega
  · intro i j ij jn
    rw [hf _ (ij.trans_lt jn), hf _ jn]
    exact rankGap Y i j ij jn

theorem countY (Y : Finset ℕ) {B : ℕ} (hy : ∀ y ∈ Y, y < B) : Y.card ≤ B := by
  have h : Y ⊆ Finset.range B := fun y h => Finset.mem_range.mpr (hy y h)
  simpa using Finset.card_le_card h

/-- No lower bound on x or fibre condition. B need not be a power of b. -/
theorem windows (b B : ℕ) (hb : 2 ≤ b) (hB : b ≤ B) (X Y : Finset ℕ)
    (hx : ∀ x ∈ X, x < b*B) (hy : ∀ y ∈ Y, y < B)
    (size : X.card^6 ≤ 10000^3*b*B^3)
    (hw : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, window b B x y = window b B u y) :
    (X.card*Y.card)^3 ≤ 1000^3*b*B^3 := by
  by_contra! big
  obtain ⟨t, p, ht, htm, hp, hpn, hnp, hl, hu⟩ :=
    scales hb hB (countY Y hy) size big
  have hb' : 0 < b := by omega
  have hB' : 0 < B := by omega
  have hq : (0:ℤ) < (b:ℤ)*B := by positivity
  have hx' (x : ℕ) (h : x ∈ X) : (x:ℤ) ≤ (b:ℤ)*B := by exact_mod_cast (hx x h).le
  obtain ⟨x, hX, u, hU, hxu, hgap⟩ := pair X _ hx' t ht htm
  let A := 3*((u:ℤ)-x)
  have ha : 3*(t:ℤ) ≤ A := by dsimp [A]; omega
  have ha' : 0 < A := by omega
  have hn : (0:ℤ) < Y.card := by omega
  have hm : (0:ℤ) < X.card := by omega
  have hnp' : (Y.card:ℤ) ≤ 81*(p:ℤ) := by omega
  have hma : (X.card:ℤ)*A ≤ 6*t*((b:ℤ)*B) := by dsimp [A]; linarith only [hgap]
  have hbig : 1000^3*((b:ℤ)*B)*(B:ℤ)^2 < ((X.card:ℤ)*Y.card)^3 := by
    rw [show 1000^3*((b:ℤ)*B)*(B:ℤ)^2 = 1000^3*b*(B:ℤ)^3 by ring]
    exact_mod_cast big
  exact applyPack hq ha' p Y (fun y h => by exact_mod_cast (hy y h).le) hp hpn
    (curvature hq (by omega) hn hnp' ha hl)
    (smallSpan hq (by omega) hm hn ha' hnp' hma hu hbig)
    (fun y h => pointExists hb' hB' (hw _ hX _ hU y h))

/-- The e = 1 rectangle bound with arbitrary block length and any base. -/
theorem rectangle (b s : ℕ) (hb : 2 ≤ b) (X Y : Finset ℕ)
    (hx : ∀ x ∈ X, b^s ≤ x ∧ x < b*b^s) (hy : ∀ y ∈ Y, y < b^s)
    (size : X.card^6 ≤ 10000^3*b*(b^s)^3)
    (hw : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, window b (b^s) x y = window b (b^s) u y) :
    (X.card*Y.card)^3 ≤ 1000^3*b*(b^s)^3 := by
  by_cases hs : s = 0
  · have hn := countY Y hy
    rw [hs, pow_zero] at size hn ⊢
    have he := Nat.mul_le_mul_left X.card hn
    have hf : X.card^3 ≤ 1000^3*b := by
      by_contra! h
      have h1 := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
      nlinarith only [h1, size, hb, Nat.mul_le_mul_left b hb]
    simpa using (Nat.pow_le_pow_left he 3).trans (by simpa using hf : (X.card*1)^3 ≤ 1000^3*b)
  exact windows b (b^s) hb (Nat.le_self_pow hs _)
    X Y (fun x h => (hx x h).2) hy size hw

#print axioms windows
#print axioms rectangle
end Lumen.Windows
