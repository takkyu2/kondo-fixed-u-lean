module

public import Kondo.TieMotion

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

variable (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u h dt : ℝ)

def tangent (η : V → ℝ) (g u h : ℝ) (i : V) :=
  Gas.Hub.tangent η g u h i - (u/4) • (1:Op V)

def piece (η : V → ℝ) (g u h dt : ℝ) :=
  backwards (factor η g u h dt) (siteList V)

def matrixProduct (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u h dt : ℝ) (n : ℕ) :=
  (exp ((-dt) • kinetic o J) * piece η g u h dt)^n

theorem product_factors (ho : Function.Injective o) (n : ℕ) :
    backwards (tiedFactor o J Prod.snd (clock dt) (exchangeAmp (Slot V n) g dt)
      (fieldAmp Prod.snd η h dt) (dt*u)) (ticks V n) =
      sequenceMat (kinetic o J) (piece η g u h dt) dt n := by
  rw [ticks,backwards_flat,sequenceMat]
  refine congrArg (fun D => backwards D (List.finRange n)) ?_
  funext k
  rw [backwards_map,piece,← backwards_motion]
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  exact row_motion o J Prod.snd (clock dt) η g u h dt (k,i) ho

theorem tangent_sum :
    -kinetic o J + (∑ i, tangent η g u h i) =
      ((Fintype.card V:ℝ) * (u/4)) • (1:Op V) - (H o J g u - h • M η) := by
  simp only [tangent,Finset.sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  rw [← add_sub_assoc,Gas.Hub.tangent_sum]
  module

end Tied

end Reduction

end Kondo
