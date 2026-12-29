module

public import Kondo.EstuaryMode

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

open DOS
variable {η : V → ℝ}

theorem pair_real (a b : ℝ) (z w : ℂ) :
    ((a:ℂ) * z * ((b:ℂ)*w)).re = a*b * (z*w).re := by
  rw [show (a:ℂ) * z * ((b:ℂ)*w) = ((a*b:ℝ):ℂ) * (z*w) by push_cast;ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem bubble_modes (E : Levels (oneBody J)) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (x i : V) :
    (freeR J s i x * freeR J s x i).re =
      modalPair E x i (fun e r => doublePole e r s) := by
  have ht : freeR J s i x = freeR J s x i :=
    congrArg (fun A => A x i) (free_trans hj s)
  rw [ht,free_modes E hj hs]
  simp only [Finset.sum_mul,Complex.re_sum]
  simp only [Finset.mul_sum,Complex.re_sum,pair_real,modalPair,doublePole]

end Chrono

end Reduction

end Kondo
