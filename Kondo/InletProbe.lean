module

public import Kondo.InletOnce

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

open Kondo.Gas

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V}
  {q s g dt T h b η a β : ℝ} {Z : VertexPoly X} {O : X → Dir → VertexPoly X}
  {i j : V} {x : X} {c : Rates X V} {σ : Spins π} {S R B : Finset V}
  {f F : Obs X} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop} {t : V → ℝ}

variable {L : List X}

omit [Fintype X] [Fintype V] in
theorem once_packet (π : X → V) (hp : L.Nodup) (hx : x ∈ L) (U : V → Gas.Mono) :
    collect π L (Function.update (blank X Mark) x (some none)) U = Gas.attach π x none U := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hp
    let w := Function.update (blank X Mark) x (some none)
    change collect π L w (attachSlot π w U y) = _
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have ha : attachSlot π w U x = Gas.attach π x none U := by simp [attachSlot,w]
      rw [ha,collect_congr (c:=blank X Mark) (fun t ht =>
        Function.update_of_ne (show t ≠ x from fun e => hn (e ▸ ht)) _ _),collect_blank]
    have he : y ≠ x := fun e => hn (e.symm ▸ h)
    rw [show attachSlot π w U y = U by simp [attachSlot,w,he,blank]]
    exact ih hd h

omit [Fintype X] in
theorem probe_unit (hL : Surface L) (hx : π x = i) :
    addAt x none (Gas.history π L (Gas.probe i)) (blank X Mark) = 1 := by
  have hh : Gas.attach π x none (Gas.probe i) = emptyPacket V := by
    funext j
    by_cases he : j = i
    · subst j
      simp only [Gas.attach,Gas.probe,hx,id_eq,Function.update_self,emptyPacket,Mono.left_one]
      rw [Mono.left,tag_self]
      simp [spinTag,cross,Mono.one]
    simp [Gas.attach,Gas.probe,hx,he]
  rw [addAt_apply,ite_eq_left (show blank X Mark x = none by rfl),Gas.history,
    once_packet π hL.1 (hL.2 x),hh]
  simp [packetTrace,emptyPacket]

end Curie

end Reduction

end Kondo
