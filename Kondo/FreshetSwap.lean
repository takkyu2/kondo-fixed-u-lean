module

public import Kondo.FreshetModes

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

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem sum_interval {D : Type} [Fintype D] (b : ℝ) {W : D → ℝ → ℝ}
    (hw : ∀ i, Continuous (W i)) :
    (∫ t in (0:ℝ)..b, ∑ i, W i t) = ∑ i, ∫ t in (0:ℝ)..b, W i t :=
  (strip_integral b hw).symm

theorem modal_interval (E : Levels (oneBody J)) (x i : V) (b : ℝ)
    (hf : ∀ e, Continuous (F e)) (hg : ∀ r, Continuous (G r)) :
    (∫ t in (0:ℝ)..b, packet E x F i t * packet E x G i t) =
      modalPair E x i (fun e r => ∫ t in (0:ℝ)..b, F e t * G r t) := by
  let A := fun k l t => overlap E x i k * overlap E x i l * (F (E.e k) t * G (E.e l) t)
  have hc (k l : V) : Continuous (A k l) := continuous_const.mul ((hf _).mul (hg _))
  have hd (k : V) : Continuous (fun t => ∑ l, A k l t) :=
    continuous_finsetSum _ (fun l _ => hc k l)
  simp only [packet_product,modalPair]
  rw [sum_interval _ hd]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_interval _ (hc k)]
  simp only [A,intervalIntegral.integral_const_mul]

end Chrono

end Reduction

end Kondo
