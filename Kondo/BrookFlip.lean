module

public import Kondo.BrookOne

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

theorem flight_turn (ht : 0 < T) (e t : ℝ) :
    flight T e (1/T-t) = flight T (-e) t := by
  rw [flight_reverse ht,flight,neg_neg,neg_mul_neg]

theorem flight_abs (ht : 0 < T) (hp : ∀ t, p (1/T-t) = p t) (e : ℝ) :
    (∫ t in (0:ℝ)..1/T, p t * flight T e t ^ 2) =
      ∫ t in (0:ℝ)..1/T, p t * flight T |e| t ^ 2 := by
  rcases le_total 0 e with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have he := intervalIntegral.integral_comp_sub_left (fun t => p t * flight T e t ^ 2)
    (a := (0:ℝ)) (b := 1/T) (1/T)
  simpa only [sub_self,sub_zero,hp,flight_turn ht] using he.symm

end Chrono

end Reduction

end Kondo
