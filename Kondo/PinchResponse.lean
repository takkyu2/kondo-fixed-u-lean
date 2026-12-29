module

public import Kondo.PinchCold
public import Kondo.KuboSize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

variable {m : ℕ}

theorem canonical_rate (m : ℕ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (ha : 0 < a)
    (hb : a ≤ Fluct.second g u T true m) :
    let n := (Fintype.card (Cube m):ℝ)
    a/(T+g/(4*n*a)) ≤ Kubo.total g u T true m/n^2 := by
  intro n
  let A := H (ordering _) (cubeJ m) g u
  let ω := gibbs A T true
  let X := M (cubeColor (m := m))
  have hn : 0 < n := Cubic.volume m
  have hz : dirichlet A ω X ≤ g*n/4 := by
    have hx := f_sum_bound (ordering _) (cubeJ m) g u cubeColor hg
      (Measurement.active hg hu ht true m)
    simp only [sq (cubeColor _),(cube_bip m).1,sum_const,card_univ,nsmul_eq_mul,mul_one] at hx
    unfold dirichlet ω X A n
    rw [Nat.cast_ofNat]
    linarith only [hx]
  change a ≤ ω (X*X) / n^2 at hb
  have he : dirichlet A ω X ≤ g/(4*n*a) * ω (X*X) := by
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity)).mp hb) (by positivity : 0 ≤ g/(4*n*a))))
    exact le_of_eq (by field_simp)
  have hr := Kubo.spin_rate cube_symm ht (Fluct.zero_pos hg hu ht true m) cubeColor
  have hw := Kubo.optimized ht
    (le_trans (by positivity) ((le_div_iff₀ (by positivity)).mp hb))
    (by positivity) he hr.2
  refine le_trans ?_ (div_le_div_of_nonneg_right hw (sq_nonneg n))
  rw [div_right_comm (ω _)]
  exact div_le_div_of_nonneg_right hb (by positivity)

end Pinch

end Kondo
