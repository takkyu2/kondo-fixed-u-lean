module

public import Kondo.KuboLower
public import Kondo.FixedMixed
public import Kondo.PortSize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

set_option exponentiation.threshold 1024

theorem mixed (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (ht : 0 < T) (hT : T ≤ g^2/160) (m : ℕ) :
    let A := H (ordering _) (cubeJ m) g u
    ∀ f : Cube m → ℝ, dirichlet A (gibbs A T false) (M f) ≤ 0.094*g^2*∑ i, f i^2 := by
  by_cases ha : g ≤ 1/2^250
  · exact (cube_fixed_u_mixed m _ (ordering_injective _) g u T hg ha hu hu' ht).2.1
  have hs := Rep.cube m hg hl hu (by linarith only [ha,hu'])
  exact (hs.response ht hT).slow


theorem spin_rate [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (hz : 0 < partitionQ (H o J g u) T c) (f : V → ℝ) :
    let A := H o J g u
    let ω := gibbs A T c
    let z := dirichlet A ω (M f)
    let b := ω (M f*M f)
    let y := T * deriv (field A (M f) T c) 0
    b-y ∈ Set.Icc (0:ℝ) (z/(6*T)) ∧
      ∀ d ∈ Set.Icc (0:ℝ) (1/2), 2*d*b-d^2*z/T ≤ y := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  exact exact_rate (H_trans _ _ _ _ hj) (OrderingField.trans f) ht (charge_H _ _ _ _)
    (M_Q f) hz (iso_zero (thermal_rotation _ _ _ _ _ _) f)

theorem cold (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (ht : 0 < T) (hT : T ≤ g^2/160) (d : Large m g) :
    let n := (Fintype.card (Cube m):ℝ)
    0.0004/(T+235*g^2/n) ≤ deriv (curve g u T false (cubeColor (m:=m))) 0/n^2 := by
  have hn := Cubic.volume m
  have hz := mixed hg hl hu hu' ht hT m cubeColor
  simp only [sq (cubeColor _),(cube_bip m).1,sum_const,card_univ,nsmul_eq_mul,mul_one] at hz
  have hb := (le_div_iff₀ (sq_pos_of_pos hn)).mp (d.square hg hl hu hu' ht hT)
  have he := spin_rate cube_symm ht (Fluct.zero_pos hg.le hu ht false m) cubeColor
  exact large ht hn hb hz he.2

end Kubo

end Kondo
