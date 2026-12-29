module

public import Kondo.LadderFlowFirst
public import Kondo.Graded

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

@[ext] structure Warp (I M : Type) where
  fields : Equiv.Perm I
  marks : Equiv.Perm M
  species : I → Bool
  polarity : M → Bool
  reverse : Bool
  deriving Fintype

namespace Warp

def core (I M : Type) : Warp I M :=
  ⟨Equiv.refl _, Equiv.refl _,fun _ => false,fun _ => false,false⟩

def next (e f : Warp I M) : Warp I M :=
  ⟨e.fields.trans f.fields,e.marks.trans f.marks,fun i => e.species i ^^ f.species (e.fields i),
    fun x => e.polarity x ^^ f.polarity (e.marks x),e.reverse ^^ f.reverse⟩

theorem next_injective (f : Warp I M) : Function.Injective (fun e => next e f) := by
  intro e g h
  have he (i) : e.fields i = g.fields i :=
    f.fields.injective (congrArg (fun v : Warp I M => v.fields i) h)
  have hm (x) : e.marks x = g.marks x :=
    f.marks.injective (congrArg (fun v : Warp I M => v.marks x) h)
  apply Warp.ext (Equiv.ext he) (Equiv.ext hm)
  · funext i
    have hh := congrArg (fun v : Warp I M => v.species i ^^ f.species (g.fields i)) h
    simpa [next,he,Bool.xor_assoc] using hh
  · funext x
    have hh := congrArg (fun v : Warp I M => v.polarity x ^^ f.polarity (g.marks x)) h
    simpa [next,hm,Bool.xor_assoc] using hh
  have hh := congrArg (fun v : Warp I M => v.reverse ^^ f.reverse) h
  simpa [next,Bool.xor_assoc] using hh

def key (e : Warp I M) : Equiv.Perm (Key I M) :=
  Equiv.prodCongr (Equiv.listEquivOfEquiv e.marks) (Equiv.listEquivOfEquiv e.fields)

theorem key_apply (e : Warp I M) (k : Key I M) :
    e.key k = (k.1.map e.marks,k.2.map e.fields) := rfl

theorem key_next (e f : Warp I M) (k : Key I M) : (e.next f).key k = f.key (e.key k) := by
  simp only [key_apply,List.map_map,next,Equiv.coe_trans]

def parity (e : Warp I M) := signBit e.reverse
def field (e : Warp I M) (i : I) := signBit (e.species i)
def tag (e : Warp I M) (x : M) := signBit (e.polarity x)
def root (e : Warp I M) (i : I) := e.parity * e.field i

def signs (f : D → ℝ) (A : List D) := (A.map f).prod

def phase (e : Warp I M) (k : Key I M) :=
  signs e.tag k.1 * signs e.field k.2 * e.parity^(k.2.length/2)

@[simp] theorem square (e : Warp I M) : e.parity * e.parity = 1 := sign_square _
@[simp] theorem field_square (e : Warp I M) (i : I) : e.field i * e.field i = 1 := sign_square _
@[simp] theorem tag_square (e : Warp I M) (x : M) : e.tag x * e.tag x = 1 := sign_square _

end Warp

end Reduction

end Kondo
