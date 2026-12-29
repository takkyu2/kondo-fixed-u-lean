module

public import Kondo.TieStart

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Gas.Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono} {u : ℝ}

open Growth

def onsite (u : ℝ) (i : V) :=
  (1-u/4) • (1:Op V) + (u/2) • (1-Q i)

def factor (η : V → ℝ) (g u h dt : ℝ) (i : V) :=
  onsite (dt*u) i + ((dt*h*η i) • (onsite (dt*u) i * atSite i locZ) +
      (-(dt*g)) • atSite i exchange)

variable (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
  (η : V → ℝ) (g u h dt : ℝ) (x : X)

theorem poly_motion (ho : Function.Injective o) :
    tiedPoly o J π τ u x = Slab.motion (kinetic o J) (onsite u (π x)) (τ x) := by
  rw [tiedPoly,eval_count,eval_count,eval_four _ _ _ _ _ ho,onsite,← double_occ]
  simp only [sub_eq_add_neg,← neg_smul,motion_add,motion_scale,motion_one]
  module

theorem row_motion (ho : Function.Injective o) :
    tiedFactor o J π τ (exchangeAmp X g dt) (fieldAmp π η h dt) (dt*u) x =
    Slab.motion (kinetic o J) (factor η g u h dt (π x)) (τ x) := by
  have hs : Slab.motion (kinetic o J) (atSite (π x) (pauli (spinTag none))) (τ x) =
      atSite (π x) (pauli (spinTag none)) := fixed_spin _ _ _ _ _
  have hz : pauli (spinTag none) = (2:ℝ) • locZ := switch_z
  rw [hz,lift_smul,motion_scale] at hs
  rw [tiedFactor,exchange_motion,poly_motion _ _ _ _ _ _ ho,hz,lift_smul,← hs,fieldAmp,
    factor,motion_add,motion_add,motion_scale,motion_scale,motion_mul,mul_smul_comm]
  module

end Tied

end Reduction

end Kondo
