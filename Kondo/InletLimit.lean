module

public import Kondo.InletField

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

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

open Tied

variable {m n : ℕ} {g u T h : ℝ} {η : Cube m → ℝ} {o : Cube m → ℕ}
  {E : Levels (oneBody (cubeJ m))}

theorem expansion (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ho : Function.Injective o) (ht : 0 < T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (i : Cube m) :
    let A := H o (cubeJ m) g u
    |gibbs (A-h • M η) T false (atSite i locZ) - h*η i/(4*T)| ≤
      h/T*((h + κ*g^2)/T) := by
  intro A
  have he := (((Tied.mean_limit o cube_symm η g u T h (Gas.packet (probe i))).sub
    (Tied.mean_limit o cube_symm η g u T 0 (Gas.packet (probe i)))).div_const 2).sub_const
      (h*η i/(4*T))
  have hd := le_of_tendsto he.abs (Curie.grid_estimate d hc ho ht hη hh hhg i)
  have hz : gibbs A T false (atSite i locZ) = 0 := by
    have hi : Isotropic (gibbs A T false) := thermal_rotation _ _ _ _ _ _
    have he := hi (atSite i raiseSᵀ)
    rw [total_local,z_plus,lift_smul,map_smul,smul_eq_mul] at he
    linarith only [he]
  unfold A at *
  rw [probe_packet,map_smul,map_smul,smul_eq_mul,smul_eq_mul,zero_smul,sub_zero,hz,
    mul_zero,sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  exact hd

end Curie

end Reduction

end Kondo
