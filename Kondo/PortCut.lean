module

public import Kondo.PortLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable [Fintype I]

def outRow (B : L → L → ℝ) (T : I → L) (A : D → L) (Z : I → D) (U : I → I → ℝ)
    (i : I) (y : L) := B (T i) y - ∑ j, U i j * B (A (Z j)) y

theorem cut_sub_row (x : L) (t : I → L) (v : I → ℝ) (B : L → L → ℝ)
    (W : List L) (f : List L → ℝ) :
    cut B x W f - ∑ j, v j * cut B (t j) W f =
      cut (fun _ y => B x y - ∑ j, v j * B (t j) y) x W f := by
  induction W generalizing f with
  | nil => simp
  | cons y W ih =>
    simp only [cut_cons,smul_eq_mul,mul_sub,sum_sub_distrib]
    rw [← ih,sub_mul,Finset.sum_mul]
    simp only [mul_assoc]
    ring

theorem no_cut (D : L → L → ℝ) (x : L) (W : List L) (f : List L → ℝ)
    (h : ∀ j ∈ W, D x j = 0) : cut D x W f = 0 := by
  induction W generalizing f with
  | nil => rfl
  | cons j W ih =>
    rw [cut_cons,h j (by simp),zero_smul,ih _ (fun y hy => h y (by simp [hy])),sub_zero]

theorem Split.contract (h : Split B T A Z C U) (i : I) (W X : List I)
    (Y : List D) (f : List L → ℝ) :
    let R := W.map (A ∘ Z) ++ (X.map T ++ Y.map A)
    cut B (T i) R f - ∑ j, U i j * cut B (A (Z j)) R f =
      (-1:ℝ)^W.length * cut C i X (fun P => f (W.map (A ∘ Z) ++ (P.map T ++ Y.map A))) := by
  intro R
  let D' := fun _ : L => outRow B T A Z U i
  have he (j) : D' (T i) (T j) = C i j := h.high i j
  have hh (x) : D' (T i) (A x) = 0 := sub_eq_zero.mpr (h.low i x)
  have hm (j) (hj : j ∈ W.map (A ∘ Z)) : D' (T i) j = 0 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    exact hh _
  have hn (j) (hj : j ∈ Y.map A) : D' (T i) j = 0 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    exact hh _
  rw [cut_sub_row (T i) (fun j => A (Z j))]
  change cut D' (T i) (W.map (A ∘ Z) ++ (X.map T ++ Y.map A)) f = _
  rw [cut_join,no_cut _ _ _ _ hm,zero_add,List.length_map,cut_join,no_cut _ _ _ _ hn,
    smul_zero,add_zero,cut_map D' i T _ _ he,smul_eq_mul]

end Reduction

end Kondo
