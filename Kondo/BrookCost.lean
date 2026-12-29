module

public import Kondo.BrookBasis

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

theorem strip_integral (b : ℝ) (hu : ∀ i, Continuous (U i)) :
    strip b U = ∫ t in (0:ℝ)..b, ∑ i, U i t :=
  (intervalIntegral.integral_finsetSum (fun i _ => (hu i).intervalIntegrable _ _)).symm

theorem packet_power (E : Levels (oneBody J)) (x : V) (b : ℝ)
    (hp : Continuous p) (hf : ∀ e, Continuous (F e)) :
    power b p (packet E x F) =
      ∑ k, (∫ t in (0:ℝ)..b, p t * (F (E.e k) t)^2) * E.U x k^2 := by
  have hc (i : V) : Continuous (fun t => p t * packet E x F i t ^ 2) :=
    hp.mul ((packet_cont E x hf i).pow 2)
  have hd (k : V) (_ : k ∈ univ) : IntervalIntegrable
      (fun t => p t * F (E.e k) t ^ 2 * E.U x k ^ 2) MeasureTheory.volume 0 b :=
    ((hp.mul ((hf _).pow 2)).mul continuous_const).intervalIntegrable _ _
  rw [power,strip_integral b hc]
  simp only [← Finset.mul_sum,packet_sq]
  conv_rhs => arg 2; ext; rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum hd]
  congr 1
  ext t
  rw [Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

end Chrono

end Reduction

end Kondo
