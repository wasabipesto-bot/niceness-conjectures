import LastLetter

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Completions
open Finset Lumen.Narrow
open scoped BigOperators Classical

variable {p R n A B k t z : ℕ} {S F : Finset ℕ}

noncomputable def baseSet (p R n A B z : ℕ) (S F : Finset ℕ) :=
  let X := words p R n R (residue p R n A z)
  let Y := words p R n 1 B
  ((X.filter (good (p*R) n S)) ×ˢ (Y.filter (good (p*R) n S))).filter
    (clean (p*R) n F)

noncomputable def extra (p R n B z : ℕ) (S : Finset ℕ) (xy : ℕ × ℕ) :=
  (S \ blocked (p*R) n z xy).filter (fun d => d < p*R ∧ fits p R n B d xy.2)

noncomputable def pairs (p R n A B z : ℕ) (S F : Finset ℕ) :=
  ((words p R (n+1) 1 A) ×ˢ (words p R (n+1) 1 B)).filter (event (p*R) n z S F)

theorem mem_base {x y : ℕ} (hr : 0 < R) :
    (x,y) ∈ baseSet p R n A B z S F ↔
      x < (p*R)^n ∧ fits p R n A z x ∧ y ∈ words p R n 1 B ∧ early (p*R) n S F (x,y) := by
  have h : x ∈ words p R n R (residue p R n A z) ↔
      x < (p*R)^n ∧ fits p R n A z x := by
    unfold words residue fits
    rw [mem_band,← pow_succ,mem_shift (by positivity : 0 < R^(n+1))]
  simp only [baseSet,mem_filter,mem_product,h,early]
  tauto

theorem split_word {x : ℕ} (hp : 0 < p) (hr : 0 < R)
    (h : x ∈ words p R (n+1) 1 A) :
    let b := p*R
    let d := digit b n x
    x%b^n ∈ words p R n 1 A ∧ d < b ∧ fits p R n A d (x%b^n) ∧ x%b^n + b^n*d = x := by
  dsimp only
  have ⟨lt,e⟩ := mem_band.mp h
  rw [mul_one] at e
  rw [pow_succ,mul_comm] at lt
  have hlt : x/(p*R)^n < p*R := (Nat.div_lt_iff_lt_mul (by positivity)).mpr lt
  have d : digit (p*R) n x = x/(p*R)^n := Nat.mod_eq_of_lt hlt
  rw [d]
  have hf : fits p R n A (x/(p*R)^n) (x%(p*R)^n) := by
    unfold fits
    rwa [Nat.mod_add_div]
  refine ⟨?_,hlt,hf,Nat.mod_add_div ..⟩
  have hn : x%(p*R)^n ∈ words p R n R (residue p R n A (x/(p*R)^n)) := by
    unfold words residue
    rw [mem_band,← pow_succ,mem_shift (by positivity : 0 < R^(n+1))]
    exact ⟨Nat.mod_lt _ (by positivity),hf⟩
  rw [← prescribed _ _ _ _ _ hr] at hn
  exact (mem_filter.mp hn).1

theorem attach_word {x d : ℕ} (hx : x < (p*R)^n) (hd : d < p*R)
    (h : fits p R n A d x) :
    let v := x+(p*R)^n*d
    v ∈ words p R (n+1) 1 A ∧ v%(p*R)^n = x ∧ digit (p*R) n v = d := by
  have ⟨lt,md,dv⟩ := place hx hd
  refine ⟨mem_band.mpr ⟨?_,?_⟩,md,?_⟩
  · rw [pow_succ]
    exact lt
  · rw [mul_one]
    exact h
  · dsimp only [digit]
    rw [dv,Nat.mod_eq_of_lt hd]

abbrev Triple := Sigma (fun _ : ℕ × ℕ => ℕ)

def pack (b n z : ℕ) (a : Triple) :=
  (a.1.1 + b^n*z, a.1.2 + b^n*a.2)

def unpack (b n : ℕ) (v : ℕ × ℕ) : Triple :=
  ⟨(v.1%b^n,v.2%b^n),digit b n v.2⟩

theorem forward (hr : 0 < R) (hz : z < p*R) (hs : z ∈ S) (hf : z ∈ F)
    {a : Triple} (ha : a ∈ (baseSet p R n A B z S F).sigma (extra p R n B z S)) :
    pack (p*R) n z a ∈ pairs p R n A B z S F ∧
    unpack (p*R) n (pack (p*R) n z a) = a := by
  rcases a with ⟨⟨x,y⟩,d⟩
  obtain ⟨h,e⟩ := mem_sigma.mp ha
  obtain ⟨hx,fx,hy,hg⟩ := (mem_base hr).mp h
  obtain ⟨hsd,hd,fd⟩ := mem_filter.mp e
  obtain ⟨h₁,m₁,d₁⟩ := attach_word hx hz fx
  obtain ⟨h₂,m₂,d₂⟩ := attach_word (mem_band.mp hy).1 hd fd
  have gx : x+(p*R)^n*z ≡ x [MOD (p*R)^n] := m₁.trans (Nat.mod_eq_of_lt hx).symm
  have gy : y+(p*R)^n*d ≡ y [MOD (p*R)^n] := m₂.trans (Nat.mod_eq_of_lt (mem_band.mp hy).1).symm
  have st := stable (z := z) (S := S) (F := F) gx gy
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,?_⟩,?_⟩
  · dsimp only [pack]
    rw [remove_last hs hf,d₁,d₂,st.1,st.2]
    exact ⟨rfl,hg,hsd⟩
  · simp only [unpack,pack,m₁,m₂,d₂]

theorem backward (hp : 0 < p) (hr : 0 < R) (hs : z ∈ S) (hf : z ∈ F)
    {v : ℕ × ℕ} (hv : v ∈ pairs p R n A B z S F) :
    unpack (p*R) n v ∈ (baseSet p R n A B z S F).sigma (extra p R n B z S) ∧
    pack (p*R) n z (unpack (p*R) n v) = v := by
  rcases v with ⟨x,y⟩
  obtain ⟨h,e⟩ := mem_filter.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨_,_,fx,rx⟩ := split_word hp hr hx
  obtain ⟨hy',hd,fy,ry⟩ := split_word hp hr hy
  have gx : x ≡ x%(p*R)^n [MOD (p*R)^n] := (Nat.mod_mod ..).symm
  have gy : y ≡ y%(p*R)^n [MOD (p*R)^n] := (Nat.mod_mod ..).symm
  have st := stable (z := z) (S := S) (F := F) gx gy
  rw [remove_last hs hf,st.1,st.2] at e
  rw [e.1] at fx rx
  refine ⟨mem_sigma.mpr ⟨(mem_base hr).mpr ⟨Nat.mod_lt _ (by positivity),fx,hy',e.2.1⟩,
    mem_filter.mpr ⟨e.2.2,hd,fy⟩⟩,Prod.ext rx ry⟩

theorem count_pairs (p R n A B : ℕ) (hp : 0 < p) (hr : 0 < R) (hz : z < p*R)
    (hs : z ∈ S) (hf : z ∈ F) :
    #(pairs p R n A B z S F) =
      ∑ xy ∈ baseSet p R n A B z S F, #(extra p R n B z S xy) := by
  rw [← card_sigma]
  symm
  apply card_bij (fun a _ => pack (p*R) n z a)
  · exact fun _ ha => (forward hr hz hs hf ha).1
  · intro a ha b hb e
    have he := congrArg (unpack (p*R) n) e
    rwa [(forward hr hz hs hf ha).2, (forward hr hz hs hf hb).2] at he
  · intro v hv
    exact ⟨unpack (p*R) n v,(backward hp hr hs hf hv).1,(backward hp hr hs hf hv).2⟩

end Lumen.Completions
