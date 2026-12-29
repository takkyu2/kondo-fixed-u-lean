module

public import Kondo.OmitGrow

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

open Kondo.Gas

variable {X I : Type} {x : X} {f : Obs X} {T : Gas.Field X → I}
  {a b c d g u dt p t : ℝ} {Z : List X} {Y : List I} {C : I → I → ℝ}
  {A B H : Gas.State X Mark I}

theorem advancing (hc : ∀ i j, C j i = -C i j) (x : X) :
    expand T (x::Z) dt g u 0 C = sweep T dt g u x (expand T Z dt g u 0 C) := by
  have h := (sourceData T dt g 0).skew_build C hc Z
  apply LinearMap.ext
  intro f
  change product4 T (dt*u) (x::Z)
    (((sourceData T dt g 0).layer x ((sourceData T dt g 0).build C Z)) f) =
    quartic (dt*u) (twin T x true) (twin T x false)
      (((sourceData T dt g 0).layer x (expand T Z dt g u 0 C)) f)
  rw [product4_cons]
  simp only [expand,Data.layer_at,LinearMap.add_apply,Data.put_at,LinearMap.comp_apply,
    map_add,map_sum,map_smul,product4_pair _ _ _ _ (h _)]

theorem Uniform.swept (h : Uniform T Y p d A) (r : MildRow dt g u p) (x : X) :
    Uniform T Y p ((1+dt*stepPrice p)*d) (sweep T dt g u x A) := by
  have hh := h.add (h.change r x)
  rwa [add_sub_cancel,← one_add_mul] at hh

theorem step_price_nn (p : ℝ) : 0 ≤ stepPrice p := by unfold stepPrice; positivity

theorem step_increment (h : 0 ≤ dt) (p : ℝ) : 1 ≤ 1+dt*stepPrice p :=
  le_add_of_nonneg_right (mul_nonneg h (step_price_nn p))

theorem Uniform.expansion (r : MildRow dt g u p) (hc : ∀ i j, C j i = -C i j)
    (h : Uniform T Y p d (Gas.vacuum C)) (Z : List X) :
    Uniform T Y p ((1+dt*stepPrice p)^Z.length*d) (expand T Z dt g u 0 C) := by
  induction Z with
  | nil => simpa only [List.length_nil,pow_zero,one_mul] using
      (show Uniform T Y p d (expand T [] dt g u 0 C) from h)
  | cons x Z ih =>
    rw [advancing hc,List.length_cons,pow_succ',mul_assoc]
    exact ih.swept r x

end Chrono

end Reduction

end Kondo
