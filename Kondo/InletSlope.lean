module

public import Kondo.InletResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {κ : ℝ}

open Tiling
variable {h g u a b k T x y t : ℝ} {F D : ℝ → ℝ} {m n : ℕ}

set_option exponentiation.threshold 650

theorem moment_estimate (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (ht : 0 < T)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (m : ℕ) :
    |moment g u T h m - h/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  let ω := gibbs (magnetic m g u h) T false
  let N : ℝ := Fintype.card (Cube m)
  have hv : 0 < N := Cubic.volume m
  have hh' (i : Cube m) : |cubeColor i * ω (atSite i locZ) - h/(4*T)| ≤
      h/T*((h + κ*g^2)/T) := by
    have he := (cube_bip m).1
    have hu : ∀ i : Cube m, |cubeColor i| ≤ 1 := fun i => Gas.unit_abs (he i)
    have hp : |ω (atSite i locZ) - h*cubeColor i/(4*T)| ≤ _ :=
      expansion d hc (ordering_injective _) ht hu hh hhg i
    have hx := mul_le_of_le_one_left (abs_nonneg (ω (atSite i locZ) - h*cubeColor i/(4*T))) (hu i)
    rw [← abs_mul,mul_sub,← mul_div_assoc,mul_left_comm (cubeColor i),he i,mul_one] at hx
    exact hx.trans hp
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => hh' i)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  change |ω (M cubeColor)/N - _| ≤ _
  simp only [M,map_sum,map_smul,smul_eq_mul]
  rw [div_sub' hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm _ N]
  exact hs

end Curie

end Reduction

end Kondo
