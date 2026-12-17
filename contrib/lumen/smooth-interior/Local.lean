-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

namespace Lumen.SmoothInterior

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def admissible (g q t : ℕ) : Prop :=
  q < 12 ∧ (q ≥ 6 → t < (if g = 1 then 6 else 3)) ∧
  (g ∈ [4,9] → 3 ≤ q → q ≤ 5 → t < 6) ∧
  (g = 1 → (3 ∣ q ∨ 4 ∣ q) ∧ Nat.gcd q 216 = Nat.gcd t 216) ∧
  (g = 4 → (3 ∣ q ∨ 2 ∣ q) ∧ Nat.gcd (2*q) 216 = Nat.gcd t 216) ∧
  (g = 8 → 24 ∣ t) ∧
  (g = 9 → Nat.gcd (3*q) 216 = Nat.gcd t 216 ∧
    (3*q % 27 = t % 27 ∨ (3*q+t) % 27 = 0))

def survivor (g q t : ℕ) : Prop :=
  (g = 1 ∧ (q = 3 ∨ q = 4) ∧ t = q) ∨
  (g = 4 ∧ q = 2 ∧ t = 4) ∨
  (g = 9 ∧ (q = 1 ∨ q = 2) ∧ t = 3*q)

instance (g q t : ℕ) : Decidable (admissible g q t) := by
  unfold admissible
  infer_instance
instance (g q t : ℕ) : Decidable (survivor g q t) := by
  unfold survivor
  infer_instance

theorem grid : [1,4,8,9].all (fun g => (List.range 15).all fun u =>
    (List.range 11).all fun v =>
      decide (admissible g (u+1) (v+1) → survivor g (u+1) (v+1))) = true := by
  decide +kernel

theorem classify (g q t : ℕ) (hg : g ∈ [1,4,8,9]) (hq : 1 ≤ q ∧ q < 16)
    (ht : 1 ≤ t ∧ t < 12) (h : admissible g q t) : survivor g q t := by
  have eq := List.all_eq_true.mp (List.all_eq_true.mp grid _ hg)
    (q-1) (List.mem_range.mpr (by omega))
  have p := List.all_eq_true.mp eq (t-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hq.1, Nat.sub_add_cancel ht.1] at p
  exact of_decide_eq_true p h

def mods : List ℤ := [32,243]
def signs : List ℤ := [1,-1]
def ks : List ℤ := [1,2,3,4]

theorem roots : mods.all (fun D => signs.all (fun s =>
    ((List.range D.toNat).map Int.ofNat).all fun a =>
      decide (a^3 % D = s % D → (3*a)%D = (3*s)%D))) = true := by
  decide +kernel

theorem lift {D a s : ℤ} (hd : D ∈ mods) (hs : s ∈ signs)
    (h : a^3 ≡ s [ZMOD D]) : 3*a ≡ 3*s [ZMOD D] := by
  have pos : 0 < D := by simp [mods] at hd; omega
  have hmem : a%D ∈ (List.range D.toNat).map Int.ofNat :=
    List.mem_map.mpr ⟨(a%D).toNat, List.mem_range.mpr
      (by have := Int.emod_lt_of_pos a pos; omega),
      Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')⟩
  have r : a%D ≡ a [ZMOD D] := by unfold Int.ModEq; rw [Int.emod_emod]
  have hr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp roots D hd) s hs)
    _ hmem
  exact (r.mul_left 3).symm.trans (of_decide_eq_true hr ((r.pow 3).trans h))

theorem finalTable : mods.all (fun D => signs.all (fun s => ks.all fun k =>
    decide ((3*s*k)^2*(3*s*k+5)%D ≠ 0))) = true := by decide +kernel

/-- A square period forces sign alignment. The digit sum excludes equal signs. -/
theorem obstruction {D A C s t k n u v : ℤ} (hd : D ∈ mods)
    (hs : s ∈ signs) (ht : t ∈ signs) (hk : k ∈ ks)
    (hA : A^3 ≡ s [ZMOD D]) (hC : C^3 ≡ t [ZMOD D])
    (h3 : A ≡ s [ZMOD 3]) (ht3 : C ≡ t [ZMOD 3])
    (hp : ¬ 27 ∣ 3*C*(3*C-2*(3*A)))
    (hl : 5*(u+v) ≡ k [ZMOD D]) (hn : n ≡ 3*A*u + 3*C*v [ZMOD D])
    (hz : D ∣ n^2*(n+1)) : False := by
  have he : s = t := by
    by_contra h
    have hdiv : 3 ∣ C-2*A := by
      simp [signs] at hs ht
      unfold Int.ModEq at h3 ht3
      omega
    have h' := dvd_mul_of_dvd_right hdiv C
    apply hp
    rw [show 3*C*(3*C-2*(3*A)) = 9*(C*(C-2*A)) by ring]
    omega
  subst t
  have hv := ((lift hd hs hA).mul_right u).add ((lift hd hs hC).mul_right v)
  have ha : 5*n ≡ 3*s*k [ZMOD D] := by
    calc
      _ ≡ 5*(3*s*u+3*s*v) [ZMOD D] := (hn.trans hv).mul_left 5
      _ = 3*s*(5*(u+v)) := by ring
      _ ≡ 3*s*k [ZMOD D] := hl.mul_left _
  have hu : D ∣ (5*n)^2*(5*n+5) := by
    rw [show (5*n)^2*(5*n+5) = 125*(n^2*(n+1)) by ring]
    exact dvd_mul_of_dvd_right hz _
  have hb := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp finalTable D hd) s hs) k hk
  exact of_decide_eq_true hb (((ha.symm.pow 2).mul (ha.symm.add_right 5)).trans
    hu.modEq_zero_int : (3*s*k)^2*(3*s*k+5) ≡ 0 [ZMOD D])

#print axioms classify
#print axioms obstruction
end Lumen.SmoothInterior
