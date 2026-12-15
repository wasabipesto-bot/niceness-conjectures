-- Contributor: Lumen, model GPT-6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

namespace Lumen.MixedBridge

-- Bit i is set precisely for i in the table of audit.py.
def allowed (x : ℤ) : Bool := (0x1b6da00000000000000000000000000000000000000000000000000008000000008000000000000000000000000000000800000000000000000000000000001000000000000000040000020000000004000000000040040000000000000000000200040000000000000000200000000000100000001800000000000000001800000200000800000000000000000001000000000000300000000000000000008000000000b4000000000000000100000000000800000000000000000000080000006000000000000000000000000000000000000100002000c000000000000001800008000001000000001a0000000000000800000000000000010000080002000000002000000000000000000000000000000000000000000000000000080000000400000000000800000c00000010000000000000000010000000020002000000400000000000006c000000000000000001800000000000000800000000000b00000000000000000040000000000001000004000140000000000300000000000000200000000000000100000000000000000000000000000000000000000000000000000000000000000200000000000000100000000000000300000000000a0000800002000000000000080000000000000000034000000000004000000000000006000000000000000000d80000000000000800000100010000000020000000000000000020000000c00000400000000000800000004000000000000000000000000000000000000000000000000000100000000100004000020000000000000000400000000000016000000002000000400006000000000000000c001000020000000000000000000000000000000000001800000040000000000000000000004000000000020000000000000000b4000000000400000000000000000030000000000002000000000000000000004000010000006000000000000000006000000020000000000010000000000000000080010000000000000000000080080000000000800000000100000080000000000000002000000000000000000000000000004000000000000000000000000000000400000000400000000000000000000000000000000000000000000000000016db6 : ℕ).testBit x.toNat

def roots : List ℤ := [1, 2, 65, 124, 133, 194, 214, 304, 386, 407, 419, 493, 554, 571, 587, 617, 716, 718, 788, 817, 881, 935, 955, 986, 995, 1018, 1045, 1142, 1169, 1192, 1201, 1232, 1252, 1306, 1370, 1399, 1469, 1471, 1570, 1600, 1616, 1633, 1694, 1768, 1780, 1801, 1883, 1973, 1993, 2054, 2063, 2122, 2185, 2186]

def middle (a c : ℤ) := (3*c-2*a)*a^2

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem root_table :
    ((List.range 2187).map Int.ofNat).filter (fun a => decide (allowed (a^3 % 6561) = true)) = roots := by
  decide +kernel

theorem test :
    roots.all (fun a => roots.all fun c =>
      decide (a % 3 = c % 3 → a % 9 ≠ c % 9 → allowed (middle a c % 6561) = true →
          allowed (middle c a % 6561) ≠ true)) = true := by
  decide +kernel

theorem reduce_middle (a c : ℤ) :
    middle (a%2187) (c%2187) % 6561 = middle a c % 6561 := by
  let u := a/2187
  let v := c/2187
  have ha : a%2187 = a-2187*u := by dsimp [u]; omega
  have hc : c%2187 = c-2187*v := by dsimp [v]; omega
  rw [ha,hc]
  change middle (a-2187*u) (c-2187*v) ≡ middle a c [ZMOD 6561]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨a^2*v + 2*a*c*u - 2*a^2*u - 4374*a*u*v - 2187*c*u^2 +
    4374*a*u^2 + 4782969*u^2*v - 3188646*u^3, ?_⟩
  unfold middle
  ring

theorem in_table (a : ℤ) (ha : allowed (a^3 % 6561) = true) : a%2187 ∈ roots := by
  have h := reduce_middle a a
  have same (x : ℤ) : middle x x = x^3 := by unfold middle; ring
  simp only [same] at h
  rw [← root_table, List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨(a%2187).toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩,
          decide_eq_true ?_⟩
  rw [h]
  exact ha

/-- All four segment tests together preclude the necessary 3-adic split. -/
theorem no_pair (a c : ℤ)
    (he : a % 3 = c % 3) (hn : a % 9 ≠ c % 9)
    (ha : allowed (a^3 % 6561) = true) (hc : allowed (c^3 % 6561) = true)
    (h₇ : allowed (middle a c % 6561) = true) (h₁ : allowed (middle c a % 6561) = true) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp test (a%2187) (in_table a ha))
    (c%2187) (in_table c hc)
  rw [← reduce_middle a c] at h₇
  rw [← reduce_middle c a] at h₁
  exact of_decide_eq_true h (by omega) (by omega) h₇ h₁

#print axioms root_table
#print axioms test
#print axioms reduce_middle
#print axioms no_pair

-- (q, absolute remainder, 3-part of q, inverse after division, positive-sign residue).
abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ

def rows : List Row := [
    (3, 3, 3, 1, 1),
    (3, 6, 3, 1, 2),
    (3, 12, 3, 1, 4),
    (3, 15, 3, 1, 5),
    (6, 6, 3, 3281, 1),
    (6, 12, 3, 3281, 2),
    (6, 24, 3, 3281, 4),
    (6, 30, 3, 3281, 5),
    (6, 42, 3, 3281, 7),
    (6, 48, 3, 3281, 8),
    (6, 60, 3, 3281, 10),
    (6, 66, 3, 3281, 11),
    (6, 78, 3, 3281, 13),
    (6, 84, 3, 3281, 14),
    (6, 96, 3, 3281, 16),
    (9, 9, 9, 1, 1),
    (12, 12, 3, 4921, 1),
    (15, 3, 3, 5249, 5249),
    (15, 6, 3, 5249, 3937),
    (15, 12, 3, 5249, 1313),
    (18, 18, 9, 3281, 1),
    (18, 36, 9, 3281, 2),
    (18, 72, 9, 3281, 4),
    (18, 90, 9, 3281, 5),
    (21, 3, 3, 2812, 2812),
    (21, 6, 3, 2812, 5624),
    (30, 6, 3, 5905, 5249),
    (30, 12, 3, 5905, 3937),
    (30, 24, 3, 5905, 1313),
    (30, 42, 3, 5905, 3938),
    (30, 48, 3, 5905, 2626),
    (30, 66, 3, 5905, 5251),
    (30, 78, 3, 5905, 2627),
    (30, 84, 3, 5905, 1315),
    (42, 6, 3, 1406, 2812),
    (42, 12, 3, 1406, 5624),
    (42, 24, 3, 1406, 4687),
    (42, 30, 3, 1406, 938),
    (42, 48, 3, 1406, 2813),
    (42, 60, 3, 1406, 1876),
    (42, 66, 3, 1406, 4688),
    (42, 78, 3, 1406, 3751),
    (54, 54, 27, 3281, 1),
    (66, 6, 3, 3877, 1193),
    (66, 12, 3, 3877, 2386),
    (66, 24, 3, 3877, 4772),
    (66, 30, 3, 3877, 5965),
    (66, 42, 3, 3877, 1790),
    (66, 48, 3, 3877, 2983),
    (66, 60, 3, 3877, 5369),
    (66, 78, 3, 3877, 2387),
    (66, 84, 3, 3877, 3580),
    (78, 6, 3, 5804, 5047),
    (78, 12, 3, 5804, 3533),
    (78, 24, 3, 5804, 505),
    (78, 30, 3, 5804, 5552),
    (78, 42, 3, 5804, 2524),
    (78, 48, 3, 5804, 1010),
    (78, 60, 3, 5804, 4543),
    (78, 66, 3, 5804, 3029),
    (90, 18, 9, 5905, 5249),
    (90, 36, 9, 5905, 3937),
    (90, 72, 9, 5905, 1313),
    (102, 6, 3, 193, 386),
    (102, 12, 3, 193, 772),
    (102, 24, 3, 193, 1544),
    (102, 30, 3, 193, 1930),
    (102, 42, 3, 193, 2702),
    (102, 48, 3, 193, 3088),
    (102, 60, 3, 193, 3860),
    (102, 66, 3, 193, 4246),
    (102, 78, 3, 193, 5018),
    (114, 6, 3, 518, 1036),
    (114, 12, 3, 518, 2072),
    (114, 24, 3, 518, 4144),
    (114, 30, 3, 518, 5180),
    (114, 42, 3, 518, 691),
    (114, 48, 3, 518, 1727),
    (114, 60, 3, 518, 3799),
    (114, 66, 3, 518, 4835),
    (126, 18, 9, 1406, 2812),
    (126, 36, 9, 1406, 5624),
    (126, 72, 9, 1406, 4687),
    (138, 6, 3, 2710, 5420),
    (138, 12, 3, 2710, 4279),
    (138, 24, 3, 2710, 1997),
    (138, 30, 3, 2710, 856),
    (138, 42, 3, 2710, 5135),
    (138, 48, 3, 2710, 3994),
    (138, 60, 3, 2710, 1712),
    (138, 66, 3, 2710, 571),
    (150, 6, 3, 1181, 2362),
    (150, 12, 3, 1181, 4724),
    (150, 24, 3, 1181, 2887),
    (150, 42, 3, 1181, 3412),
    (150, 48, 3, 1181, 5774),
    (150, 66, 3, 1181, 6299),
    (174, 6, 3, 3733, 905),
    (174, 12, 3, 3733, 1810),
    (174, 24, 3, 3733, 3620),
    (174, 30, 3, 3733, 4525),
    (174, 42, 3, 3733, 6335),
    (174, 48, 3, 3733, 679),
    (174, 60, 3, 3733, 2489),
    (186, 6, 3, 1799, 3598),
    (186, 12, 3, 1799, 635),
    (186, 24, 3, 1799, 1270),
    (186, 30, 3, 1799, 4868),
    (186, 42, 3, 1799, 5503),
    (186, 48, 3, 1799, 2540)]

def valid : Row → Bool
  | (q,t,g,v,x) => decide (g ≠ 0 ∧ g*6561 ∣ (3:ℤ)^19 ∧
      v*q % (g*6561) = g % (g*6561) ∧ v*t % (g*6561) = g*x % (g*6561) ∧
      allowed (x % 6561) = true ∧ allowed (-x % 6561) = true)

theorem valid_table : rows.all valid = true := by
  decide +kernel

def reachable (m z : ℤ) : Prop :=
  ∃ q t g v x : ℤ, (q,t,g,v,x) ∈ rows ∧
    (q*z ≡ t [ZMOD m] ∨ q*z ≡ -t [ZMOD m])

theorem residue {m z : ℤ} (hm : 3^19 ∣ m) (hz : reachable m z) :
    allowed (z % 6561) = true := by
  obtain ⟨q,t,g,v,x,hr,ht⟩ := hz
  have h := List.all_eq_true.mp valid_table (q,t,g,v,x) hr
  unfold valid at h
  obtain ⟨hg,hd,hq,hv,ha,hb⟩ := of_decide_eq_true h
  change v*q ≡ g [ZMOD g*6561] at hq
  change v*t ≡ g*x [ZMOD g*6561] at hv
  have aux {y w : ℤ} (hy : q*z ≡ y [ZMOD m]) (hw : v*y ≡ g*w [ZMOD g*6561]) :
      z % 6561 = w % 6561 := by
    apply Int.ModEq.mul_left_cancel' hg
    calc
      g*z ≡ v*q*z [ZMOD g*6561] := hq.symm.mul_right z
      _ = v*(q*z) := mul_assoc _ _ _
      _ ≡ v*y [ZMOD g*6561] := (hy.of_dvd (hd.trans hm)).mul_left v
      _ ≡ g*w [ZMOD g*6561] := hw
  rcases ht with hpos | hneg
  · rw [aux hpos hv]
    exact ha
  · have hx : v*(-t) ≡ g*(-x) [ZMOD g*6561] := by
      rw [mul_neg, mul_neg]
      exact hv.neg
    rw [aux hneg hx]
    exact hb

/-- Four signed congruences from the 110-row table are incompatible with the split. -/
theorem incompatible {m a c : ℤ} (hm : 3^19 ∣ m)
    (he : a % 3 = c % 3) (hn : a % 9 ≠ c % 9)
    (ha : reachable m (a^3)) (hc : reachable m (c^3))
    (h₇ : reachable m (middle a c)) (h₁ : reachable m (middle c a)) : False :=
  no_pair a c he hn (residue hm ha) (residue hm hc) (residue hm h₇) (residue hm h₁)

#print axioms valid_table
#print axioms incompatible

theorem unit9 {a z : ℤ} (ha : a % 3 ≠ 0) (hz : 9 ∣ a*z) : 9 ∣ z := by
  have check : ((List.range 9).map Int.ofNat).all (fun u =>
      ((List.range 9).map Int.ofNat).all fun v =>
        decide (u % 3 ≠ 0 → u*v % 9 = 0 → v = 0)) = true := by decide +kernel
  have mem (x : ℤ) : x%9 ∈ (List.range 9).map Int.ofNat :=
    List.mem_map.mpr ⟨(x%9).toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg (by omega)⟩
  have t := List.all_eq_true.mp (List.all_eq_true.mp check _ (mem a)) _ (mem z)
  have h : a*z%9 = 0 := Int.dvd_iff_emod_eq_zero.mp hz
  rw [Int.mul_emod] at h
  exact Int.dvd_iff_emod_eq_zero.mpr (of_decide_eq_true t (by omega) h)

theorem square_constraint {m a c : ℤ} (hm : 3^19 ∣ m)
    (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0)
    (hs : 27 ∣ 3*c*(3*c-2*(3*a)) → m ∣ 3*c*(3*c-2*(3*a)))
    (ht : 27 ∣ 3*a*(2*(3*c)-3*a) → m ∣ 3*a*(2*(3*c)-3*a)) :
    a % 3 = c % 3 := by
  by_contra hn
  have h81 : 81 ∣ m := dvd_trans (by decide : (81:ℤ) ∣ 3^19) hm
  rw [show 3*c*(3*c-2*(3*a)) = 9*(c*(c-2*a)) by ring] at hs
  rw [show 3*a*(2*(3*c)-3*a) = 9*(a*(2*c-a)) by ring] at ht
  have cancel (b y : ℤ) (hb : b % 3 ≠ 0) (hy : 3 ∣ y)
      (hp : 27 ∣ 9*(b*y) → m ∣ 9*(b*y)) : 9 ∣ y := by
    have h : 3 ∣ b*y := dvd_mul_of_dvd_right hy b
    have f := h81.trans (hp (by omega))
    exact unit9 hb (by omega)
  have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hc3 : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hy := cancel c (c-2*a) hc (by omega) hs
  have hz := cancel a (2*c-a) ha (by omega) ht
  omega

theorem digit_constraint {m a c n u v : ℤ} (hm : 3^19 ∣ m)
    (ha : a % 3 ≠ 0) (hl : 1 ≤ 5*(u+v)-m) (hr : 5*(u+v)-m ≤ 4)
    (hw : n ≡ 3*(a*u+c*v) [ZMOD 27]) (hd : 729 ∣ n^2*(n+1)) :
    a % 9 ≠ c % 9 := by
  have check : ((List.range 729).map Int.ofNat).all (fun z =>
      decide (z % 3 = 0 → z^2*(z+1) % 729 = 0 → z % 27 = 0)) = true := by
    decide +kernel
  have mem : n%729 ∈ (List.range 729).map Int.ofNat :=
    List.mem_map.mpr ⟨(n%729).toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg (by omega)⟩
  have h : n % 729 ≡ n [ZMOD 729] := by unfold Int.ModEq; omega
  have h' : (n%729)^2*(n%729+1) ≡ n^2*(n+1) [ZMOD 729] :=
    (h.pow 2).mul (h.add_right 1)
  unfold Int.ModEq at hw h'
  have hn := of_decide_eq_true (List.all_eq_true.mp check _ mem) (by omega)
    (h'.trans (Int.dvd_iff_emod_eq_zero.mp hd))
  intro he
  have hv := (show a ≡ c [ZMOD 9] from he).mul_right v
  unfold Int.ModEq at hv
  have hu : 9 ∣ a*(u+v) := by rw [mul_add]; omega
  have := unit9 ha hu
  have h9 := dvd_trans (by decide : (9:ℤ) ∣ 3^19) hm
  omega

/-- Inputs from the length and digit sums, the two square periods and the
    rational table. The small congruences on the two quotients are derived. -/
theorem obstruction {m a c n u v : ℤ} (hm : 3^19 ∣ m)
    (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0)
    (hl : 1 ≤ 5*(u+v)-m) (hr : 5*(u+v)-m ≤ 4)
    (hw : n ≡ 3*(a*u+c*v) [ZMOD 27]) (hd : 729 ∣ n^2*(n+1))
    (hs : 27 ∣ 3*c*(3*c-2*(3*a)) → m ∣ 3*c*(3*c-2*(3*a)))
    (ht : 27 ∣ 3*a*(2*(3*c)-3*a) → m ∣ 3*a*(2*(3*c)-3*a))
    (hA : reachable m (a^3)) (hC : reachable m (c^3))
    (h₇ : reachable m (middle a c)) (h₁ : reachable m (middle c a)) : False :=
  incompatible hm (square_constraint hm ha hc hs ht)
    (digit_constraint hm ha hl hr hw hd) hA hC h₇ h₁

#print axioms obstruction
end Lumen.MixedBridge
