module

public import Kondo.TieTrace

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

theorem both_kernel (F : X → X → ℝ) (i : X) :
    both i (Gas.kernel F) =
      Gas.kernel (fun x y => F x y + if x = i ∧ y = i then 1/2 else 0) := by
  funext ⟨o,x,b⟩ ⟨v,y,c⟩
  cases o <;> cases v <;> cases b <;> cases c <;>
    simp [both,addHalf,contact,Gas.kernel,pairing,diagonalSpin,and_comm] <;> ring

theorem marked_eq (F : X → X → ℝ) (hz : Z.Nodup) :
    markedCov F Z = Gas.kernel (fun x y => F x y + if x = y ∧ x ∈ Z then 1/2 else 0) := by
  induction Z with
  | nil => simp [markedCov]
  | cons i Z ih =>
    obtain ⟨hi,hz⟩ := List.nodup_cons.mp hz
    rw [show markedCov F (i::Z) = both i (markedCov F Z) by rfl,ih hz,both_kernel]
    apply congrArg Gas.kernel
    funext x y
    by_cases hx : x = i
    · subst x
      simp [hi,eq_comm]
    simp [hx]

theorem marked_all [DecidableEq X] (F : Matrix X X ℝ) (hd : 0 < dt) (hz : Surface Z) :
    markedCov (raw dt F) Z = packet dt (halfShift dt F) := by
  rw [marked_eq _ hz.1,packet]
  apply congrArg Gas.kernel
  funext x y
  by_cases h : x = y
  · subst y
    simp [raw,halfShift,hz.2,add_div]
    field_simp
  simp [raw,halfShift,h]

end Tied

end Reduction

end Kondo
