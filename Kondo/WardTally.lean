module

public import Kondo.WardForm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}

namespace Warp

def tally (e : Warp I M) (u : Key I M) (A : List I) := e.phase (u.1,u.2++A)

def pull (e : Warp I M) (G : Input I M) (u : Key I M) (A : List I) :=
  e.tally u A * G (e.key u) (A.map e.fields)

theorem tally_eq (e : Warp I M) (u : Key I M) (A : List I) :
    e.tally u A = signs e.tag u.1 * (signs e.field u.2 * signs e.field A) *
      e.parity^((u.2.length+A.length)/2) := by
  simp [tally,phase]

theorem pull_sample (e : Warp I M) (G : Input I M) :
    sample (e.pull G) = e.twist (sample G) := by
  funext k
  simp only [sample,pull,tally,twist,key_apply,List.nil_append,List.map_nil]

theorem pull_boundary (e : Warp I M) (G : Input I M) :
    boundary (e.pull G) = e.twist (boundary G) := by
  funext k
  simp only [boundary,pull,tally,twist,List.append_nil,List.map_nil]

theorem tally_swap (e : Warp I M) (u : Key I M) (A B L : List I) :
    e.tally u (A++B++L) = e.tally u (B++A++L) := by
  simp only [tally_eq,List.length_append,signs_append,add_comm A.length B.length]
  ring

theorem tally_skip (e : Warp I M) (u : Key I M) (i j : I) (B A : List I) :
    e.tally u (B++j::i::A) = e.tally u (B++i::j::A) := by
  simp only [tally_eq,signs_append,signs_cons,List.length_append,List.length_cons]
  ring

theorem tally_two (e : Warp I M) (u : Key I M) (i j : I) (B A : List I) :
    e.tally u (B++i::j::A) =
      e.tally u (B++A) * (e.parity * e.field i * e.field j) := by
  simp only [tally_eq,signs_append,signs_cons,List.length_append,List.length_cons]
  rw [show (u.2.length+(B.length+(A.length+1+1)))/2 =
    (u.2.length+(B.length+A.length))/2 + 1 by omega,pow_succ]
  ring

theorem tally_tail (e : Warp I M) (u : Key I M) (i j : I) (A : List I) :
    e.tally (tailKey j u) A = e.tally u (i::A) * (e.field i * e.field j) := by
  simp only [tally_eq,tailKey,signs_cons,List.length_cons]
  rw [show u.2.length+1+A.length = u.2.length+(A.length+1) by omega]
  generalize he : e.field i = x
  have hh := e.field_square i
  rw [he] at hh
  linear_combination -(signs e.tag u.1 * signs e.field u.2 * e.field j * signs e.field A *
    e.parity^((u.2.length+(A.length+1))/2)) * hh

theorem tally_mark (e : Warp I M) (u : Key I M) (i : I) (A : List I)
    (ho : sector 1 k) :
    e.tally (markKey k u) (k.2++A) =
      e.tally u (i::A) * (e.field i * e.phase k) := by
  have hn : k.2.length % 2 = 1 := ho
  simp only [phase,tally_eq,markKey,signs_cons,List.length_cons,signs_append,List.length_append]
  rw [show (u.2.length+(k.2.length+A.length))/2 =
    (u.2.length+(A.length+1))/2+k.2.length/2 by omega,pow_add]
  linear_combination -(signs e.tag u.1 * signs e.field u.2 * signs e.field A *
    e.parity^((u.2.length+(A.length+1))/2) * signs e.tag k.1 * signs e.field k.2 *
    e.parity^(k.2.length/2)) * e.field_square i

end Warp

end Reduction

end Kondo
