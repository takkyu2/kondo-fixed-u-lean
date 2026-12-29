module

public import Kondo.TieLeg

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

theorem expand_switch (hc : ∀ x y, A y x = -A x y) (i : X) :
    expand id Z dt g r φ A f (countPair i false ++ (countPair i true ++ W)) =
      expand id Z dt g r φ A f (countPair i true ++ (countPair i false ++ W)) := by
  have he := expand_skew (dt:=dt) (g:=g) (φ:=φ) A id r Z hc f (countPair i false) (countPair i true) W
  norm_num [countPair] at he ⊢
  exact he

theorem expand_quartet (hc : ∀ x y, A y x = -A x y) (i : X) :
    expand id Z dt g r φ A f (countPair i false ++ (countPair i true ++ W)) =
      expand id Z dt g r φ A f (quartet i ++ W) := by
  have hx := expand_skew (dt:=dt) (g:=g) (φ:=φ) A id r Z hc f
  exact (hx.tail [(true,i,false)]).skip (true,i,true) (false,i,true) (false,i,false) W

theorem expand_four (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z) (hw : Off i W) :
    let R := expand id Z dt g r φ A f
    expand id Z dt g r φ (both i A) f (countPair i false ++ (countPair i true ++ W)) =
      R (quartet i ++ W) - (1/2)*(R (countPair i true ++ W) + R (countPair i false ++ W))
        + 1/4*R W := by
  intro R
  have h₁ (o) : (o,i,false) ∉ countPair i true ++ W := by simp [countPair,off_notMem hw]
  have h₂ (o) : (o,i,true) ∉ countPair i false ++ W := by simp [countPair,off_notMem hw]
  rw [both,expand_contact (half_flip hc i true) hi (h₁ _) (h₁ _),
    expand_switch (half_flip hc i true) i,expand_contact hc hi (h₂ _) (h₂ _),
    expand_contact hc hi (off_notMem hw _ _) (off_notMem hw _ _),
    ← expand_switch hc i,expand_quartet hc i]
  unfold R
  ring

end Tied

end Reduction

end Kondo
