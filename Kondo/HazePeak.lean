module

public import Kondo.HazeRange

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

omit [Fintype I] in
theorem conduit_tr (A : Matrix I I ℝ) : (conduit A)ᵀ = conduit Aᵀ := by
  ext i j
  simp [conduit,eq_comm (a:=j.1) (b:=i.1),eq_comm (a:=j.2.2) (b:=i.2.2)]

theorem conduit_schur (ha : schur A ≤ a) : schur (conduit A) ≤ a := by
  apply schur_bound (conduit_le ha)
  rw [conduit_tr]
  exact conduit_le ((schur_sym A).le.trans ha)

omit [Fintype I] in
theorem conduit_id [DecidableEq I] :
    conduit (1:Matrix I I ℝ) = 1 := by
  ext ⟨o,x,z⟩ ⟨v,y,w⟩
  simp only [conduit,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype I] in
theorem stamp_scale (A : Matrix I I ℝ) (dt : ℝ) :
    stamp dt A = dt • Matrix.of (Reduction.packet dt A) := rfl

theorem unstamp (hd : 0 < dt) (ha : Aᵀ = A) (hb : B*A = A*B) :
    Matrix.of (Reduction.packet dt B) * conduit A =
      Matrix.of (Reduction.packet dt (A*B)) := by
  have h := (stamp_comm ha hb dt).trans (stamp_left ha hb dt)
  rw [stamp_scale,stamp_scale,smul_mul_assoc] at h
  exact smul_right_injective _ hd.ne' h

end Chrono

end Reduction

end Kondo
