module

public import Kondo.InletLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

open Tied

variable {m n : ℕ} {g u T h : ℝ} {η : Cube m → ℝ} {o : Cube m → ℕ}
  {E : Levels (oneBody (cubeJ m))}

set_option exponentiation.threshold 650

theorem relative (d : FixedRange g u) (hc : 2^82*g^2 ≤ T)
    (ht : 0 < T) (hhg : h ≤ 2^23*g*T) :
    (h+2^67*g^2)/T ≤ 1/2^14 := by
  rw [div_le_iff₀ ht]
  linarith only [hhg,mul_le_mul_of_nonneg_right d.weak ht.le,hc,ht]

theorem response (d : FixedRange g u) (hc : 2^82*g^2 ≤ T)
    (ho : Function.Injective o) (ht : 0 < T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (i : Cube m) :
    let A := H o (cubeJ m) g u
    |gibbs (A-h • M η) T false (atSite i locZ)| ≤ 0.251*h/T := by
  intro A
  have he := (expansion d (hot hc) ho ht hη hh hhg i).trans
    (mul_le_mul_of_nonneg_left (relative d hc ht hhg) (by positivity))
  have hx : |h*η i/(4*T)| ≤ h/T/4 := by
    rw [abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by positivity : 0 < 4*T)]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hh.le (hη i))
      (by positivity : 0 ≤ 4*T)).trans_eq (by ring)
  have hs := (abs_add_le _ _).trans (add_le_add he hx)
  rw [sub_add_cancel] at hs
  exact hs.trans (by
    rw [mul_div_assoc]
    linarith only [show 0 < h/T by positivity])

end Curie

end Reduction

end Kondo
