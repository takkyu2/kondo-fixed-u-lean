module

public import Kondo.ChainPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
theorem evalF_pick [DecidableEq D] (x : D →₀ ℝ) (k : D) :
    evalF x (fun j => if j = k then 1 else 0) = x k := by
  rw [evalF,Finsupp.sum,sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  intro hk
  simp [Finsupp.notMem_support_iff.mp hk]

variable [Fintype I]

def onLeft (A : Matrix I I ℝ) (W : I → Wire I M) (i : I) :=
  ∑ j, A i j • W j

def onRight (W : I → Wire I M) (A : Matrix I I ℝ) (i : I) :=
  bindF (W i) fun k => ∑ j, Finsupp.single (k.1,j) (A k.2 j)

theorem left_eval (A : Matrix I I ℝ) (W : I → Wire I M) (i : I) (l : Link I M → ℝ) :
    evalF (onLeft A W i) l = ∑ j, A i j * evalF (W j) l := by
  simp only [onLeft,evalF_sum,evalF_scale]

theorem right_eval (W : I → Wire I M) (A : Matrix I I ℝ) (i : I) (l : Link I M → ℝ) :
    evalF (onRight W A i) l = evalF (W i) (fun k => ∑ j, A k.2 j * l (k.1,j)) := by
  simp only [onRight,evalF_bind,evalF_sum,evalF_single]

theorem left_at (A : Matrix I I ℝ) (W : I → Wire I M) (i : I) (k : Link I M) :
    onLeft A W i k = ∑ j, A i j * W j k := by
  rw [← evalF_pick,left_eval]
  simp only [evalF_pick]

theorem right_at (W : I → Wire I M) (A : Matrix I I ℝ) (i : I) (m : List M) (j : I) :
    onRight W A i (m,j) = ∑ k, W i (m,k) * A k j := by
  rw [← evalF_pick,right_eval]
  have he (l : Link I M) :
      (∑ x, A l.2 x * (if (l.1,x) = (m,j) then 1 else 0)) =
      ∑ y, (if l = (m,y) then 1 else 0) * A y j := by
    rcases l with ⟨a,b⟩
    by_cases h : a = m <;> simp [h]
  refine (evalF_same (z:=W i) (y:=fun l => ∑ y, (if l = (m,y) then 1 else 0) * A y j)
    (fun l _ => he l)).trans ?_
  rw [evalF,Finsupp.sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← evalF_pick (W i),evalF,Finsupp.sum,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

def sectionAt (W : I → Wire I M) (m : List M) : Matrix I I ℝ :=
  Matrix.of fun i j => W i (m,j)
def unmarked (W : I → Wire I M) := sectionAt W []

theorem section_left (A : Matrix I I ℝ) (W : I → Wire I M) (m : List M) :
    sectionAt (onLeft A W) m = A * sectionAt W m := by
  ext i j
  rw [Matrix.mul_apply]
  exact left_at _ _ _ _

theorem section_right (W : I → Wire I M) (A : Matrix I I ℝ) (m : List M) :
    sectionAt (onRight W A) m = sectionAt W m * A := by
  ext i j
  rw [Matrix.mul_apply]
  exact right_at _ _ _ _ _

omit [Fintype I] in
theorem section_ext (h : ∀ m, sectionAt W m = sectionAt Z m) : W = Z := by
  funext i
  ext k
  exact congrArg (fun A : Matrix I I ℝ => A i k.2) (h k.1)

omit [Fintype I] in
theorem section_add (W Z : I → Wire I M) (m : List M) :
    sectionAt (W+Z) m = sectionAt W m + sectionAt Z m := by
  ext i j
  exact Finsupp.add_apply _ _ _

end Reduction

end Kondo
