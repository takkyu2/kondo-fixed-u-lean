module

public import Kondo.TerminalEnd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

/-- Conjugation by Z (false) or X (true), on both sorts of spin. -/
def mirrorBit (d : Bool) (p : Gas.Tag) := decide ((if d then p.2 else p.1) = 1)

def pauliChar (d : Bool) (p : Gas.Tag) := signBit (mirrorBit d p)

def pauliWarp (X : Type) (d : Bool) : Warp (Gas.Field X) (Token X) :=
  ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    ⟨fun t => d ^^ t,fun t => d ^^ t,by intro z; cases d <;> cases z <;> rfl,by intro z; cases d <;> cases z <;> rfl⟩),Equiv.refl _,
    fun i => !d && i.2.2,fun m => mirrorBit d (axis m.2),false⟩

theorem pauli_add (d : Bool) (p t : Gas.Tag) :
    pauliChar d (p+t) = pauliChar d p * pauliChar d t := by
  have hh : mirrorBit d (p+t) = (mirrorBit d p ^^ mirrorBit d t) := by
    revert d p t
    decide
  rw [pauliChar,hh,sign_xor]
  rfl

theorem pauli_sep (p t : Gas.Tag) (h : ∀ d, pauliChar d p = pauliChar d t) : p = t := by
  have hs (d) : mirrorBit d p = mirrorBit d t := by
    have hh := h d
    unfold pauliChar at hh
    cases ha : mirrorBit d p <;> cases hb : mirrorBit d t <;> first | rfl | norm_num [ha,hb] at hh
  exact (by decide : ∀ i j, (∀ d, mirrorBit d i = mirrorBit d j) → i = j) p t hs

def chargeSum (l : List (Token X)) := (l.map fun v => axis v.2).sum

theorem pauli_scalar (d : Bool) (l : List (Token X)) :
    (pauliWarp X d).phase (l,[]) = pauliChar d (chargeSum l) := by
  simp only [Warp.phase,Warp.signs_nil,List.length_nil,Nat.zero_div,pow_zero,mul_one]
  induction l with
  | nil => cases d <;> norm_num [chargeSum,pauliChar,mirrorBit]
  | cons t l ih =>
    rw [Warp.signs_cons,ih,show chargeSum (t::l) = axis t.2 + chargeSum l by simp [chargeSum],
      pauli_add]
    rfl

theorem pauli_square (d : Bool) (p : Gas.Tag) : pauliChar d p * pauliChar d p = 1 := sign_square _
theorem pauli_abs (d : Bool) (p : Gas.Tag) : |pauliChar d p| = 1 :=
  Warp.abs_eq_one (pauli_square _ _)

end Reduction

end Kondo
