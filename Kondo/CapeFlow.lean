module

public import Kondo.CapeWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {p : ℝ}

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

theorem Mild.pressure (H : Mild ω g p) (hω : State ω) (hf : ∀ i, |f i| ≤ 1)
    (ht : 0 < t) (hl : t ≤ 2^23*g) :
    Real.log (moment ω f t) ≤ (p/2)*(Fintype.card V:ℝ)*t^2/2 := by
  let n := (Fintype.card V:ℝ)
  let F := fun x => Real.log (moment ω f x) - (p/2)*n*x^2/2
  have hd (x : ℝ) : HasDerivAt F (ω (M f * weight f x)/moment ω f x - (p/2)*n*x) x := by
    convert (((moment_deriv ω f x).log (moment_positive hω f x).ne').sub
      ((((hasDerivAt_id' x).pow 2).const_mul ((p/2)*n)).div_const 2)) using 1
    ring
  have hm : AntitoneOn F (Set.Icc (0:ℝ) t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [sub_nonpos, div_le_iff₀ (moment_positive hω f x)]
    exact (H.slope hω hf hx.1 (hx.2.le.trans hl)).trans_eq (by unfold n; ring)
  have hh := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  simpa only [F,moment_zero hω,Real.log_one,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_div,sub_zero,sub_nonpos,n] using hh

end Impulse

end Reduction

end Kondo
