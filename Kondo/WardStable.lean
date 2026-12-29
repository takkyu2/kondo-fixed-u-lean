module

public import Kondo.WardSplice
public import Kondo.WardChoice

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
variable [Fintype I] [Fintype M]

namespace Warp

variable {s δ : ℝ}

omit [Fintype M] in
theorem Fits.free_fixed (he : e.Fits C U d V) :
    e.act (wind (cables V) U letter) = wind (cables V) U letter := by
  apply fixed_of
  exact fun i l => transport_splice he.fixed he.free i l

omit [Fintype M] in
theorem Fits.wind_act (he : e.Fits C U d V) (dt : ℝ) (P : I → Poly I M) :
    e.act (wind (cables V) (weighted dt C) P) = wind (cables V) (weighted dt C) (e.act P) := by
  funext i
  obtain ⟨j,rfl⟩ := e.fields.surjective i
  apply evalF_ext
  intro l
  rw [act_eval]
  exact (transport_splice he.fixed (he.fire P dt) j l).symm

theorem Fits.loaded (he : e.Fits C U d V) (hp : e.act P = P)
    (h : Loaded (cables V) dt C U P Q) :
    Loaded (cables V) dt C U P (e.act Q) := by
  have hx : Q = fun i => clip (((P + wind (cables V) U letter) +
      wind (cables V) (weighted dt C) Q) i) := funext h
  have hy := congrArg e.act hx
  rw [act_clip,act_add,act_add,he.wind_act,hp,he.free_fixed] at hy
  exact fun i => congrFun hy i

theorem Fits.resolved (he : e.Fits C U d V) (hp : e.act P = P)
    (k : Solved dt C U d q δ s V P Q) : e.act Q = Q := by
  have h := k.level
  have hs := h.scale
  have hq := mul_pos h.account hs
  have ha := amp_pos hs
  exact Driven.unique (he.loaded hp k.full.response) k.full.response
    (h.cost.cables h.hd hq (by unfold highPrice; positivity))
    h.hd hq (by positivity) k.gate.high k.gate.tight

theorem choose_both (h : Level V d q δ s) (hg : Gate dt C U d s) :
    ∃ P Q, Solved dt C U d q δ s V P Q ∧
      ∀ e : Warp I M, e.Fits C U d V →
        e.act P = P ∧ e.act Q = Q ∧ e.act (push U Q) = push U Q := by
  obtain ⟨P,Q,hQ,hP⟩ := choice h hg
  refine ⟨P,Q,hQ,?_⟩
  intro e he
  have hh := he.resolved (hP e he) hQ
  exact ⟨hP e he,hh,he.push hh⟩

end Warp

end Reduction

end Kondo
