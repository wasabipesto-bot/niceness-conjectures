import LumenEdges

/- Contributor: Lumen, model GPT-6
   Two short triples enclose a sparse triple, issue 185. -/
namespace Lumen.Windows

structure Point (q B A L C : ℤ) where
  x : ℤ
  z : ℤ
  lo : -q ≤ A*x^2 + L*x + C - q*B*z
  hi : A*x^2 + L*x + C - q*B*z ≤ q

namespace Point
variable {q B A L C : ℤ}
local notation "P" => Point q B A L C

def edge (x y : P) (h : x.x < y.x) (s : 9*(y.x-x.x) ≤ B) : Edge q B where
  h := y.x-x.x
  a := A*(x.x+y.x)+L
  r := y.z-x.z
  pos := sub_pos.mpr h
  small := s
  lo := by linarith only [x.lo, y.hi]
  hi := by linarith only [x.hi, y.lo]

theorem shortEdge (hq : 0 < q) (ha : 0 < A) (x y z : P)
    (h : x.x < y.x) (k : y.x < z.x) (s : 9*(z.x-x.x) ≤ B)
    (hc : A*(z.x-x.x)^3 ≤ 2*q*B) :
    ∃ e : Edge q B, A*e.h^2 ≤ 2*q ∧ 2*A*x.x+L ≤ e.a ∧ e.a ≤ 2*A*z.x+L := by
  let e := x.edge y h (by omega)
  let f := y.edge z k (by omega)
  have dh : f.a-e.a = A*(e.h+f.h) := by dsimp [e, f, edge]; ring
  have ds : e.h+f.h = z.x-x.x := by dsimp [e, f, edge]; ring
  have he := e.pos
  have hf := f.pos
  have eq : e.Same f := by
    apply e.lock f hq
    · exact sub_nonneg.mp (dh.symm ▸ (by positivity : 0 ≤ A*(e.h+f.h)))
    rw [dh]
    rw [← ds] at hc
    have u : 4*e.h*f.h ≤ (e.h+f.h)^2 := by linarith only [sq_nonneg (e.h-f.h)]
    linarith only [hc, mul_le_mul_of_nonneg_left u (show 0 ≤ A*(e.h+f.h) by positivity)]
  have hp := e.productBound f A eq dh
  have hx := mul_lt_mul_of_pos_left h ha
  have hz := mul_lt_mul_of_pos_left k ha
  rcases le_total e.h f.h with ht | ht
  · refine ⟨e, ?_, ?_, ?_⟩
    · linarith only [hp, mul_le_mul_of_nonneg_left ht (mul_pos ha he).le]
    · dsimp [e, edge]; linarith only [hx]
    · dsimp [e, edge]; linarith only [hx, hz]
  · refine ⟨f, ?_, ?_, ?_⟩
    · linarith only [hp, mul_le_mul_of_nonneg_left ht (mul_pos ha hf).le]
    · dsimp [f, edge]; linarith only [hx, hz]
    · dsimp [f, edge]; linarith only [hz]

theorem exclude (hq : 0 < q) (ha : 0 < A) (p : ℤ) (hp : 0 < p)
    (hpq : 2*q < A*p^2) (a b c u v w d e f : P)
    (ab : a.x < b.x) (bc : b.x < c.x) (cu : c.x ≤ u.x)
    (uv : u.x+p ≤ v.x) (vw : v.x+p ≤ w.x)
    (wd : w.x ≤ d.x) (de : d.x < e.x) (ef : e.x < f.x)
    (s : 9*(f.x-a.x) ≤ B) (hc : A*(c.x-a.x)^3 ≤ 2*q*B)
    (hd : A*(f.x-d.x)^3 ≤ 2*q*B) : False := by
  obtain ⟨l, hl, ll, lr⟩ := shortEdge hq ha a b c ab bc (by omega) hc
  obtain ⟨r, hr, rl, rr⟩ := shortEdge hq ha d e f de ef (by omega) hd
  have hcd : c.x < d.x := by omega
  have hlr : l.a ≤ r.a := by linarith only [lr, rl, mul_lt_mul_of_pos_left hcd ha]
  have hprod : A*l.h*r.h ≤ 2*q := by
    linarith only [hl, hr, mul_nonneg ha.le (sq_nonneg (l.h-r.h))]
  have hlp := l.pos
  have hrp := r.pos
  have heq : l.Same r := by
    apply l.lock r hq hlr
    have hspan : 0 ≤ f.x-a.x := by omega
    have hB : 0 < B := by omega
    have h1 : r.a-l.a ≤ 2*A*(f.x-a.x) := by linarith only [rr, ll]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hlp hrp).le,
      mul_le_mul_of_nonneg_right hprod hspan, mul_le_mul_of_nonneg_left s hq.le,
      mul_pos hq hB]
  let g := u.edge v (by omega) (by omega)
  let j := v.edge w (by omega) (by omega)
  have inside (x y : P) (h : x.x < y.x) (hs : 9*(y.x-x.x) ≤ B)
      (hx : c.x ≤ x.x) (hy : y.x ≤ d.x) : l.Same (x.edge y h hs) := by
    apply l.betweenEdges r _ hq heq
    · dsimp [edge]
      linarith only [lr, mul_le_mul_of_nonneg_left hx ha.le, mul_lt_mul_of_pos_left h ha]
    · dsimp [edge]
      linarith only [rl, mul_le_mul_of_nonneg_left hy ha.le, mul_lt_mul_of_pos_left h ha]
  have hg : l.Same g := inside u v _ _ cu (by omega)
  have hj : l.Same j := inside v w _ _ (by omega) wd
  have hgj := g.trans l j (l.flip g hg) hj
  have ho := g.productBound j A hgj (by dsimp [g, j, edge]; ring)
  have h1 : p ≤ g.h := by dsimp [g, edge]; omega
  have h2 : p ≤ j.h := by dsimp [j, edge]; omega
  linarith only [hpq, ho, mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 hp.le g.pos.le) ha.le]

end Point
end Lumen.Windows
