module

public import Kondo.FiberGap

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

variable {I L V : Type} [Fintype I] [Fintype L] [Fintype V]
  {F R D A : I → I → ℝ} {s b a : ℝ} {q : I → ℕ}

def tag (s : ℝ) : I ⊕ I → ℝ := Sum.elim (fun _ => 1) (fun _ => amp s)
def inverseTag (s : ℝ) (i : I ⊕ I) := (tag s i)⁻¹

def joint (F A : I → I → ℝ) := augment F A 0

def adjusted (F A : I → I → ℝ) (s : ℝ) (i j : I ⊕ I) :=
  inverseTag s i * inverseTag s j * joint F A i j

omit [Fintype I] in
theorem tag_pos (h : 0 < s) (i : I ⊕ I) : 0 < tag s i := by
  cases i
  · exact one_pos
  exact amp_pos h

theorem joint_eq (F A : I → I → ℝ) (i j : I ⊕ I) :
    joint F A i j = bilinear F (Sum.elim atom A i) (Sum.elim atom A j) := by
  have h : privateNoise I (0:I → I → ℝ) i j = 0 := by cases i <;> cases j <;> rfl
  simp [joint,augment,Noise.path,h]

theorem joint_flip (hf : ∀ i j, F j i = -F i j) (A : I → I → ℝ) (i j) :
    joint F A j i = -joint F A i j := by
  rw [joint_eq,joint_eq,bilinear_skew hf]

theorem adjusted_flip (hf : ∀ i j, F j i = -F i j) (A : I → I → ℝ) (s : ℝ) (i j) :
    adjusted F A s j i = -adjusted F A s i j := by
  rw [adjusted,adjusted,joint_flip hf];ring

end Chrono

end Reduction

end Kondo
