import FMLower

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

def successful (q b u v : ℝ) :=
  (range (units b u v)).filter fun i : ℕ =>
    Long (graph q b ((start b u:ℝ)+i)) (speed q b ((start b u:ℝ)+i))

theorem as_card (q b u v : ℝ) :
    mass q b u v = (#(successful q b u v):ℝ) := by
  rw [mass,total]
  simp only [indicator,hit,successful,sum_boole]

def first (b : ℝ) := successful (3/2) b ((1/2)^2) ((2/3)^2)
def second (b : ℝ) := successful (2/3) b ((2/3)^3) ((199/200)^3)

theorem coefficient :
    weight (3/2) ((1/2)^2) ((2/3)^2) +
    weight (2/3) ((2/3)^3) ((199/200)^3) = 337879303/540000000 := by
  rw [weight,weight,square_cube (by norm_num),square_cube (by norm_num),
    cube_square (by norm_num),cube_square (by norm_num)]
  norm_num

theorem first_mass (hk : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    b*(337879303/540000000) - (100*b/K + 146) ≤
      (#(first b):ℝ) + (#(second b):ℝ) := by
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have he := one_le_pow₀ (one_le_pow₀ h1 (n:=2)) (n:=4)
  have h20 : 20 ≤ b := by
    have h : (700:ℝ) ≤ 700*((K:ℝ)^2)^4 := by linarith
    linarith only [pow_le_pow_left₀ (by norm_num) h 2,hb]
  have hl := lower squares h20 hk hb
  have hr := lower cubes h20 hk hb
  rw [as_card] at hl hr
  rw [first,second,← coefficient]
  rw [show (100:ℝ)*b/K = 50*b/K+50*b/K by ring]
  linarith only [hl,hr]

def threshold : ℝ := (700*((10000:ℝ)^2)^4)^2

theorem before_exclusions (hb : threshold ≤ b) :
    615/1000*b ≤ (#(first b):ℝ) + (#(second b):ℝ) := by
  have ht : (700*((↑(10000:ℕ):ℝ)^2)^4)^2 ≤ b := by
    simpa only [Nat.cast_ofNat,threshold] using hb
  have h := first_mass (K:=10000) (by decide) ht
  rw [Nat.cast_ofNat] at h
  unfold threshold at hb
  linarith only [h,hb]

end Lumen.FirstMass
end
