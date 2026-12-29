module

public import Kondo.ArrivalLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I : Type} {dt T u g s q δ : ℝ} {φ : X → ℝ} {L : List X}
  {F R K : Gas.Field X → Gas.Field X → ℝ}
  {O : X → Dir → VertexPoly X} {V : Gas.Field X → VertexPoly X}

variable {A B : SpinState X} {Y : List (Gas.Field X)} {f : Obs X} {Z : VertexPoly X}

theorem probe_scale (a : ℝ) :
    probePair (a • A) Z f Y = a * probePair A Z f Y :=
  evalF_factor Z a _

theorem probe_sub : probePair (A-B) Z f Y = probePair A Z f Y - probePair B Z f Y :=
  evalF_diff Z _ _

theorem SlotRule.scale (h : SlotRule A O dt g φ) (a : ℝ) :
    SlotRule (a • A) O dt g φ := by
  intro x f W
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,h x f W,probe_scale,mul_add,
    Finset.mul_sum,mul_left_comm a]

def contrast (a : ℝ) (A B : SpinState X) (y : Bool) : SpinState X :=
  if y then A else a • (A-B)

def contrastField (a : ℝ) (φ : X → ℝ) (y : Bool) (x : X) : ℝ :=
  if y then φ x else a*φ x

theorem contrast_used (ha : SlotRule A O dt g φ) (hb : SlotRule B O dt g 0)
    (r : ℝ) (y : Bool) (x : X) (f : Obs X) (Y : List (Gas.Field X)) :
    contrast r A B y (used x f) Y =
      contrastField r φ y x * contrast r A B true (addAt x none f) Y +
      ∑ a, dt * angle g a * probePair (contrast r A B y) (O x a) (addAt x (some a) f) Y := by
  cases y
  · simp only [contrast,contrastField,Bool.false_eq_true,ite_false,ite_true,probe_scale,probe_sub,
      LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,LinearMap.sub_apply,Pi.sub_apply,ha x f Y,
      hb x f Y,Pi.zero_apply,zero_mul,zero_add,add_sub_assoc,← Finset.sum_sub_distrib,
      mul_add,Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  exact ha _ _ _

end Reduction

end Kondo
