module

public import Kondo.PortWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}
variable {P K : I → I → ℝ} {D' : D → D → ℝ}
variable {W W' : Weight I M} {O Q : Poly I M} [Fintype I]
variable [Fintype M] {K' : I → I → ℝ}

structure Division [Fintype I] (K K' C U : I → I → ℝ) : Prop where
  flip : ∀ i j, K' j i = - K' i j
  rule : ∀ i j, K i j = C i j + ∑ k, U i k * ∑ l, U j l * K' k l

theorem Division.incl (_h : Division K K' C U) (hk : ∀ i j, K j i = -K i j)
    (hb : Reproduces B T K') : Reproduces (extend K U B T) Sum.inl K :=
  ⟨extend_flip hk hb.1 U T,fun _ _ => rfl⟩

theorem Effective.pass (h : Effective W dt F P K V) (hd : Division K K' C U)
    (ho : ∀ i, InSector 1 (R i)) (he : ∀ i, Exact C U (joined dt C V) (V i) (R i)) :
    Effective W dt F (mult P U) K' (push U R) := by
  refine ⟨hd.flip,fun i => InSector.sum _ _ (fun j _ => (ho j).smul _),?_⟩
  intro L B T hb
  have ht := h.law (hd.incl h.flip hb)
  have hs := lift_split h.flip hb hd.rule
  have hu := ht.pass hs h.odd he
  rw [hs.lift] at hu
  exact hu

theorem Observes.pass (h : Observes W W' F P K O) (e : Effective W dt F P K V)
    (hd : Division K K' C U) (he : Exact C U (joined dt C V) O Q) :
    Observes W W' F (mult P U) K' Q := by
  intro L B T hb m Y
  have ht := e.law (hd.incl e.flip hb)
  have hs := lift_split e.flip hb hd.rule
  have hu := he.insert ht hs e.odd m Y
  rw [hs.lift,← h (hd.incl e.flip hb)] at hu
  have hr := congrFun (congrFun (hs.lift W' F P) m) Y
  exact hr.symm.trans hu.symm

end Reduction

end Kondo
