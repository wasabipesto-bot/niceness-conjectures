import PrefixLaw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R m l i A c a₀ : ℕ} [NeZero p] [NeZero R]

theorem fixed400 (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hl : 1 ≤ l) (hl' : l ≤ 801) (hd : 160900 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Letter p R)) (hU : 0 ∉ U)
    (hsize : 100^(2000*1) ≤ p^3) :
    ‖gap p R (i-(i/100)) (i/100) ((i/100)-l) c a₀ (test U)‖^1000 ≤ 1 / (p:ℝ)^i := by
  have he : i-(i/100)+(i/100) = i := by omega
  have hv : R^(i-(i/100)+(i/100))*c ≡ 1 [MOD p^(i-(i/100)+(i/100))] := by rwa [he]
  rw [fixed_gap hc hv (Nat.sub_le _ _) (by omega) a₀ U hU]
  exact absorb (N:=1) hp.pos hsize
    (weighted400 hp hp' ha ha' hc hR hl hl' hd hi U)

theorem fixedA (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hm : m = i / (100*(A+1))) (hl : 1 ≤ l) (hd : 2*l+7 ≤ m)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Letter p R)) (hU : 0 ∉ U)
    (hsize : 100^(2000*(A+1)) ≤ p^3) :
    ‖gap p R (i-m) m (m-l) c a₀ (test U)‖^(1000*(A+1)) ≤ 1 / (p:ℝ)^i := by
  have hle : m ≤ i := by rw [hm]; exact Nat.div_le_self _ _
  have he : i-m+m = i := by omega
  have hv : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [he]
  rw [fixed_gap hc hv (Nat.sub_le _ _) (by omega) a₀ U hU]
  exact absorb (N:=(A+1)) hp.pos hsize
    (weightedA hp hp' ha ha' hc hR hm hl hd hi U)

variable {I : Type} {n : ℕ}

theorem timed400 (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R^2 ≤ p^15)
    (hl : 1 ≤ l) (hl' : l ≤ 801) (hd : 160900 ≤ i)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Letter p R)) (hU : 0 ∉ U)
    (s : Finset I) (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a ≤ 1)
    (tuple : I → Fin n → Letter p R) (due : I → Fin n → ℕ)
    (t u : ℝ) (hu : |u| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hsize : (L*(100^i * Real.exp (2*|t|)))^(2000*1) ≤ ((p:ℝ)^i)^3) :
    (L*‖gap p R (i-(i/100)) (i/100) ((i/100)-l) c a₀ (exponentialTest U s w tuple due t u)‖)^1000 ≤
      1 / (p:ℝ)^i := by
  have he : i-(i/100)+(i/100) = i := by omega
  have hv : R^(i-(i/100)+(i/100))*c ≡ 1 [MOD p^(i-(i/100)+(i/100))] := by rwa [he]
  rw [timed_gap (l:=l) hc hv (by omega) a₀ U hU s w tuple due t u]
  exact budget (N:=1) hp.pos hL hsize
    (deadline400 hp hp' ha ha' hc hR hl hl' hd hi U s w hw hs tuple due t u hu)

theorem timedA (hp : p.Prime) (hp' : 5 ≤ p) (ha : a₀.Coprime p)
    (ha' : a₀ < p) (hc : p.Coprime R) (hR : R ≤ p^A)
    (hm : m = i / (100*(A+1))) (hl : 1 ≤ l) (hd : 2*l+7 ≤ m)
    (hi : R^i*c ≡ 1 [MOD p^i]) (U : Finset (Letter p R)) (hU : 0 ∉ U)
    (s : Finset I) (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a ≤ 1)
    (tuple : I → Fin n → Letter p R) (due : I → Fin n → ℕ)
    (t u : ℝ) (hu : |u| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hsize : (L*(100^i * Real.exp (2*|t|)))^(2000*(A+1)) ≤ ((p:ℝ)^i)^3) :
    (L*‖gap p R (i-m) m (m-l) c a₀ (exponentialTest U s w tuple due t u)‖)^(1000*(A+1)) ≤
      1 / (p:ℝ)^i := by
  have hle : m ≤ i := by rw [hm]; exact Nat.div_le_self _ _
  have he : i-m+m = i := by omega
  have hv : R^(i-m+m)*c ≡ 1 [MOD p^(i-m+m)] := by rwa [he]
  rw [timed_gap (l:=l) hc hv (by omega) a₀ U hU s w tuple due t u]
  exact budget (N:=(A+1)) hp.pos hL hsize
    (deadlineA hp hp' ha ha' hc hR hm hl hd hi U s w hw hs tuple due t u hu)

end Lumen.Law
end
