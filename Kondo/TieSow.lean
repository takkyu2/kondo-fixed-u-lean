module

public import Kondo.TiePair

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

variable {P Q G : List (Gas.Field X) → ℝ}

def Off (i : X) (Y : List (Gas.Field X)) := ∀ w ∈ Y, w.2.1 ≠ i

theorem off_pair (hy : Off i Y) {j : X} (hj : j ≠ i) (a b : Bool) :
    Off i ((true,j,a)::(false,j,b)::Y) := by
  simp only [Off,List.forall_mem_cons]
  exact ⟨hj,hj,hy⟩

theorem sow_same (hi : i ∉ Z) (hy : Off i Y)
    (he : ∀ W, Off i W → P W = Q W - a * G W) :
    sow P dt g φ Z f Y = sow Q dt g φ Z f Y - a * sow G dt g φ Z f Y := by
  induction Z generalizing f Y with
  | nil =>
    simp [sow_nil,bottom,he _ hy]
    ring
  | cons x Z ih =>
    obtain ⟨hx,hz⟩ : i ≠ x ∧ i ∉ Z := by simpa using hi
    have hm (m : Vertex) :
        let I := (sourceData id dt g φ).fork x m
        let F := addAt x ((sourceData id dt g φ).mark m) f
        prependPair I (sow P dt g φ Z F) Y =
          prependPair I (sow Q dt g φ Z F) Y - a * prependPair I (sow G dt g φ Z F) Y := by
      rcases m with _|⟨z,b⟩
      · exact ih hz hy
      exact ih hz (off_pair hy (Ne.symm hx) _ _)
    simp only [sow_cons,Gas.Data.layer_at,LinearMap.add_apply,Gas.Data.put_at,Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [ih hz hy]
    rw [mul_add a,Finset.mul_sum,add_sub_add_comm,← Finset.sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [hm]
    ring

end Tied

end Reduction

end Kondo
