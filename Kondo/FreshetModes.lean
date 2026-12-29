module

public import Kondo.FreshetStatic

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

def overlap (E : Levels (oneBody J)) (x i k : V) := E.U x k * E.U i k

def modalPair (E : Levels (oneBody J)) (x i : V) (G : ℝ → ℝ → ℝ) :=
  ∑ k, ∑ l, overlap E x i k * overlap E x i l * G (E.e k) (E.e l)

theorem packet_product (E : Levels (oneBody J)) (x i : V) (F G : ℝ → ℝ → ℝ) (t : ℝ) :
    packet E x F i t * packet E x G i t =
    modalPair E x i (fun e r => F e t * G r t) := by
  simp only [packet,Finset.sum_mul]
  simp only [Finset.mul_sum,modalPair,overlap]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem modal_limit (E : Levels (oneBody J)) (x i : V)
    {l : Filter ℝ} {H : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ k j, Tendsto (fun t => H t (E.e k) (E.e j)) l (𝓝 (G (E.e k) (E.e j)))) :
    Tendsto (fun t => modalPair E x i (H t)) l (𝓝 (modalPair E x i G)) :=
  tendsto_finsetSum univ fun k _ => tendsto_finsetSum univ fun j _ =>
    (h k j).const_mul (overlap E x i k * overlap E x i j)

end Chrono

end Reduction

end Kondo
