module

public import Kondo.TieForm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

theorem expand_cons (hc : ∀ x y, A y x = -A x y) (i : X) (Z : List X) (f : Obs X) :
    expand id (i::Z) dt g r φ A f =
      quartic (dt*r) (twin id i true) (twin id i false)
        (((sourceData id dt g φ).layer i (expand id Z dt g r φ A)) f) := by
  have h := (sourceData id dt g φ).skew_build A hc Z
  change product4 id (dt*r) (i::Z)
    (((sourceData id dt g φ).layer i ((sourceData id dt g φ).build A Z)) f) = _
  rw [product4_cons]
  simp only [expand,Gas.Data.layer_at,LinearMap.add_apply,Gas.Data.put_at,LinearMap.comp_apply,
    map_add,map_sum,map_smul,product4_pair _ _ _ _ (h _)]

theorem expand_eval (hc : ∀ x y, A y x = -A x y) (i : X) (Z : List X) (f : Obs X)
    (W : List (Gas.Field X)) :
    let R := fun f => quartic (dt*r) (twin id i true) (twin id i false) (expand id Z dt g r φ A f)
    expand id (i::Z) dt g r φ A f W =
      R f W + (φ i * R (addAt i none f) W +
        ∑ a, exchangeAmp X g dt i a *
          ∑ b, sg (axis a) b * R (addAt i (some a) f) (legPair i a b ++ W)) := by
  intro R
  rw [expand_cons hc,Gas.Data.layer_at,LinearMap.add_apply,Gas.Data.put_at,map_add,map_sum]
  have h := expand_skew (dt:=dt) (g:=g) (φ:=φ) A id r Z hc
  simp only [map_smul,quartic_pair _ _ _ _ (h _)]
  simp only [R,Fintype.sum_option,Fintype.sum_prod_type,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,sourceData,Option.map,prependPair_at,prependPair_none,
    id_eq,legPair,List.cons_append,List.nil_append,mul_sum,exchangeAmp]
  congr 2
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end Tied

end Reduction

end Kondo
