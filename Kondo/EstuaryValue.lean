module

public import Kondo.EstuaryAngle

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

def pairArea (e r : ℝ) := -Real.pi * (exchangeWeight e r + exchangeWeight r e)

theorem area_angle (he : e ≠ 0) (hr : r ≠ 0) :
    (e-r)*pairArea e r = poleAngle e - poleAngle r := by
  rcases he.lt_or_gt with hn|hp <;> rcases hr.lt_or_gt with hq|hs
  · simp [poleAngle,pairArea,exchangeWeight,not_lt.mpr hn.le,not_lt.mpr hq.le]
  · have h : r-e ≠ 0 := by linarith
    simp only [poleAngle,pairArea,exchangeWeight,not_lt.mpr hn.le,hn,hs,false_and,
      and_self,↓reduceIte,zero_add]
    field_simp
    ring
  · have h : e-r ≠ 0 := by linarith
    simp only [poleAngle,pairArea,exchangeWeight,not_lt.mpr hq.le,hq,hp,false_and,
      and_self,↓reduceIte,add_zero]
    field_simp
    ring
  simp [poleAngle,pairArea,exchangeWeight,hp,hs,not_lt.mpr hp.le,not_lt.mpr hs.le]

end Chrono

end Reduction

end Kondo
