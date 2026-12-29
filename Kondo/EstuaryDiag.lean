module

public import Kondo.EstuaryOff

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

theorem double_repeated (e s : ℝ) :
    doublePole e e s = (e^2 - s^2)/(e^2 + s^2)^2 := by
  simp [doublePole,poleDen,Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,
    div_mul_div_comm,sq,← sub_div]

theorem double_deriv (e : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => t/(e^2+t^2)) (doublePole e e s) s := by
  have hn : e^2+s^2 ≠ 0 := by positivity
  have hd := (hasDerivAt_id' s).div (((hasDerivAt_id' s).pow 2).const_add (e^2)) hn
  convert hd using 1
  simp only [double_repeated,Nat.cast_ofNat,Pi.pow_apply]
  ring

end Chrono

end Reduction

end Kondo
