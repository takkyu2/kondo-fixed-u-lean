module

public import Kondo.MeasurementBoth
public import Kondo.FluctFinite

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

open Reduction.SectorField

def moment (g u T s : ℝ) (c : Bool) (m : ℕ) :=
  gibbs (H (ordering _) (cubeJ m) g u) T c (measured cubeColor s)

def gap (g u T s : ℝ) (c : Bool) (m : ℕ) :=
  freeBox g u T 0 c m - freeBox g u T (2*T*s) c m

theorem bounds (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 ≤ s)
    (h1 : s ≤ 1) (c : Bool) (m : ℕ) :
    let n := (Fintype.card (Cube m):ℝ)
    Real.exp (gap g u T s c m*n/T) ≤ moment g u T s c m ∧
    moment g u T s c m ≤ Real.exp ((gap g u T s c m + g*s^2)*n/T) := by
  intro n
  let A := H (ordering _) (cubeJ m) g u
  let B := A-(2*T*s) • M cubeColor
  have hx : 0 < partitionQ A T c := Fluct.zero_pos hg hu ht c m
  have hy : 0 < partitionQ B T c := Reduction.SectorField.positive hg hu ht _ c m
  have hn : 0 < n := Cubic.volume m
  have he : gap g u T s c m*n/T = Real.log (partitionQ B T c) - Real.log (partitionQ A T c) := by
    simp only [gap,freeBox,zero_smul,sub_zero]
    unfold B A n
    field_simp
    ring
  have hb := raw cube_symm (ordering _) hg u ht (cube_bip m).1 hs h1 c
  dsimp only at hb
  rw [show (gap g u T s c m + g*s^2)*n/T = g*s^2*n/T+gap g u T s c m*n/T by ring,
    Real.exp_add,he,Real.exp_sub,Real.exp_log hx,Real.exp_log hy,
    div_le_iff₀' hx,← mul_div_assoc,le_div_iff₀' hx,moment,measured,normalized hx]
  exact hb

end Measurement

end Kondo
