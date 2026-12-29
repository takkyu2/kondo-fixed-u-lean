module

public import Kondo.BraggForm
public import Kondo.CubeWarm
public import Kondo.SlabOperator

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

open Kondo.Flow

def state (m : ℕ) (g u T : ℝ) := gibbs (H (ordering _) (cubeJ m) g u) T false

theorem legal (m : ℕ) (g u : ℝ) (ht : 0 < T) : State (state m g u T) :=
  FilterSpin.grand_state (H_trans _ _ _ _ cube_symm) ht

theorem z_test {V : Type} [Fintype V] {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω)
    (o : V → ℕ) (J : V → V → ℝ) (hg : 0 ≤ g) (u T : ℝ) (j : V) :
    dirichlet (H o J g u) ω (atSite j locZ) + 2*T*ω (atSite j locZ ^ 2) ≤ g/4+T/2 := by
  let f := fun i => if i=j then (1:ℝ) else 0
  have hx : M f = atSite j locZ := by simp [M,f,ite_smul]
  have hb := f_sum_bound o J g u f hg hw
  rw [hx] at hb
  have he : (∑ i, f i^2) = 1 := by simp [f,ite_pow]
  rw [he,mul_one] at hb
  have hz : ω (atSite j locZ ^ 2) = 1/4 := by
    rw [sq]
    exact hw.zz_self j
  rw [dirichlet,Nat.cast_ofNat,hz]
  linarith only [hb]

def reading {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u T a : ℝ) (j i : V) :=
  η i * gibbs (H o J g u) T false (Slab.slab (H o J g u) o a i * atSite j locZ)

def signal (m : ℕ) (g u T a : ℝ) (j : Cube m) :=
  reading (ordering _) (cubeJ m) cubeColor g u T a j

end Bragg

end Kondo
