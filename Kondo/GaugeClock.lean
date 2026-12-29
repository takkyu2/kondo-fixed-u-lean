module

public import Kondo.GaugeBox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}

namespace GaugeMap

def clock (n : ℕ) : GaugeMap (Fin n) :=
  ⟨finRotate n,Mesh.wrap,fun i => (_root_.sq _).symm.trans (wrap_sq i)⟩

def mirror (n : ℕ) : GaugeMap (Fin n) :=
  ⟨⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩,fun _ => 1,fun _ => one_mul _⟩

theorem clock_lap (n : ℕ) (dt : ℝ) : (clock n).Matches (lap n dt) (lap n dt) := by
  have hh : (clock n).Matches (Mesh.turn n) (Mesh.turn n) := matches_of rfl
  rw [lap_form]
  exact (((clock n).matches_one.sub hh).add ((clock n).matches_one.sub hh.transp)).smul _

theorem clock_line (hT : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (v : ℝ) :
    (clock n).Matches (halfLine n dt T v) (halfLine n dt T v) :=
  (matches_of (e:=clock n) (turn_commute hT hd hn v)).add ((clock n).matches_one.smul _)

theorem mirror_turn (n : ℕ) : (mirror n).Matches (Mesh.turn n) (Mesh.turn n)ᵀ := by
  intro i j
  change Mesh.turn n i.rev j.rev = 1*1*Mesh.turn n j i
  have hc : finRotate n i.rev = j.rev ↔ finRotate n j = i := by
    rw [Fin.ext_iff,Fin.ext_iff,next_val,next_val,Fin.val_rev,Fin.val_rev]
    split_ifs <;> omega
  simp only [Mesh.turn,of_apply,hc,one_mul]
  split
  next he =>
    rw [Mesh.wrap,Mesh.wrap,Fin.val_rev]
    have := congrArg Fin.val he
    rw [next_val] at this
    split at this <;> split_ifs <;> first | rfl | omega
  rfl

theorem mirror_lap (n : ℕ) (dt : ℝ) : (mirror n).Matches (lap n dt) (lap n dt) := by
  have hh := mirror_turn n
  have ht := hh.transp
  rw [transpose_transpose] at ht
  rw [lap_form]
  have h := ((mirror n).matches_one.sub hh).add ((mirror n).matches_one.sub ht)
  rw [add_comm (1-(Mesh.turn n)ᵀ)] at h
  exact h.smul _

end GaugeMap

end Reduction

end Kondo
