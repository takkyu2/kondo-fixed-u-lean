module

public import Kondo.MeasurementSmall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

theorem step {x y : ℝ} (hx : 0 ≤ x) (hy : x + 1 ≤ y) :
    Real.exp x + 1 ≤ Real.exp y := by
  have h := Real.add_one_le_exp (y-x)
  have h2 : 2 ≤ Real.exp (y-x) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at h3
  linarith only [Real.add_one_le_exp x,hx,h3]

theorem likely (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 < s)
    (h1 : s ≤ 1) (c : Bool) (m : ℕ) (ha : 0 ≤ a)
    (hb : b ≤ gap g u T s c m/(2*T*s))
    (hn : 1 ≤ 2*s*(b-a)*(Fintype.card (Cube m):ℝ)) :
    Real.exp (-s*(Fintype.card (Cube m):ℝ)) ≤ tail g u T a c m := by
  let n := (Fintype.card (Cube m):ℝ)
  have he : 2*s*a*n + 1 ≤ gap g u T s c m*n/T := by
    rw [le_div_iff₀ ht]
    rw [le_div_iff₀ (by positivity)] at hb
    unfold n
    linarith only [mul_le_mul_of_nonneg_right hb (Cubic.volume m).le,
      mul_le_mul_of_nonneg_right hn ht.le]
  have hx := (step (by unfold n; positivity) he).trans
    ((bounds hg hu ht hs.le h1 c m).1.trans (small hg hu ht hs.le a c m))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s*n))
  rw [← Real.exp_add,neg_mul,show s*n+-(s*(Fintype.card (Cube m):ℝ)) = 0
    by unfold n;ring,Real.exp_zero]
  exact le_of_add_le_add_left hx

end Measurement

end Kondo
