module

public import Kondo.LadderFlowScreen
public import Kondo.ChainPhysical

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X : Type} [Fintype X] [DecidableEq X] {s t : ℝ} {Ω D : Matrix X X ℝ}

theorem four_resolvent (p : Peak Ω D) (hs : 0 < s) :
    Mesh.cut Ω s = (1/16:ℝ) • Mesh.cut Ω (4*s) +
      (15/16:ℝ) • (Mesh.cut Ω (4*s) * Mesh.cut Ω s) := by
  have ht : 0 < 4*s := by positivity
  have hx : Mesh.mass Ω (4*s) = Mesh.mass Ω s + (15*s^2) • (1 : Matrix X X ℝ) := by
    rw [Mesh.mass,Mesh.mass,add_assoc,← add_smul,show (4*s)^2=s^2+15*s^2 by ring]
  have he := congrArg (fun A => green Ω (4*s) * A * green Ω s) hx
  rw [p.left ht,one_mul,mul_add,add_mul,mul_assoc (green Ω _) (Mesh.mass _ _),
    p.right hs,mul_one,mul_smul_comm,mul_one,smul_mul_assoc] at he
  unfold Mesh.cut
  conv_lhs => rw [he]
  rw [smul_add,smul_smul,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  congr 2 <;> ring

omit [Fintype X] [DecidableEq X] in
theorem conduit_combo (A B : Matrix X X ℝ) (a b : ℝ) :
    conduit (a • A + b • B) = a • conduit A + b • conduit B := by
  ext i j
  simp only [conduit,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  split <;> simp

theorem conduit_norm {A : Matrix X X ℝ} (h : Mesh.schur A ≤ 1) : ‖conduit A‖ ≤ 1 := by
  apply Mesh.from_rows zero_le_one
  intro i
  have he := conduit_sum A i (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans_le ((Mesh.schur_row _ _).trans h)

open Kondo.DOS
variable {m n : ℕ} {dt T : ℝ} {E : Levels (oneBody (cubeJ m))}

def panes (m n : ℕ) (dt s : ℝ) := conduit (Mesh.cut (omega m n dt) s)

theorem physical_screens (z : Detailed E n dt T) : Screens (panes m n dt) := by
  have hp := om_peak m n dt
  constructor
  · intro l hl
    exact conduit_norm ((physical m z.step z.exact_dt).cut_le hl)
  · intro s l hs hl
    rw [panes,panes,← conduit_mul,← conduit_mul,hp.filters hs hl]
  intro l hl
  unfold panes
  conv_lhs => rw [four_resolvent hp hl,conduit_combo,conduit_mul]

theorem shutter_eq (m n : ℕ) (dt s : ℝ) :
    shutter m n dt s = panes m n dt s * panes m n dt s :=
  conduit_mul _ _

end Reduction

end Kondo
