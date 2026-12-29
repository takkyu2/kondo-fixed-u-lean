module

public import Kondo.PauliPass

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

variable [Fintype X] {W W' : Weight (Gas.Field X) (Token X)}
  {F₀ R K N C₀ U₀ H₀ : Gas.Field X → Gas.Field X → ℝ}
  {V₀ : Gas.Field X → VertexPoly X} {Z Z' : VertexPoly X}

structure PairRead (W W' : Weight (Gas.Field X) (Token X)) (F₀ R K : Gas.Field X → Gas.Field X → ℝ)
    (a : Dir) (Z : VertexPoly X) : Prop where
  main : Observes W W' F₀ R K Z
  one : ∀ d, Observes W W' F₀ R K (reflectPair d a Z)
  two : Observes W W' F₀ R K (reflectPair true a (reflectPair false a Z))

theorem PairRead.initial [DecidableEq X] (W : Weight (Gas.Field X) (Token X)) (F₀ : Gas.Field X → Gas.Field X → ℝ)
    (x : X) (a : Dir) :
    PairRead W (tagSeed W (pauliPair x a)) F₀ (identityRow _) F₀ a (pauliPair x a) := by
  refine ⟨observes_tag _ _,fun d => ?_,?_⟩ <;>
    simp only [reflect_initial] <;> exact observes_tag _ _

theorem PairRead.pass (h : PairRead W W' F₀ R K a Z) (hv : Effective W dt F₀ R K V₀)
    (hd : Division K N C₀ U₀)
    (hh : ∀ d, (pauliWarp X d).Fits C₀ U₀ H₀ V₀)
    (he : Exact C₀ U₀ (joined dt C₀ V₀) Z Z') :
    PairRead W W' F₀ (mult R U₀) N a Z' := by
  have ht (d) : Exact C₀ U₀ (joined dt C₀ V₀) (reflectPair d a Z) (reflectPair d a Z') :=
    he.twist_pair (hh d) hv.odd _
  exact ⟨h.main.pass hv hd he,fun d => (h.one d).pass hv hd (ht d),
    h.two.pass hv hd ((ht false).twist_pair (hh true) hv.odd _)⟩

theorem PairRead.projected (h : PairRead W W' F₀ R K a Z) :
    Observes W W' F₀ R K (projectedPair a Z) := by
  apply (h.main.half (h.one false)).half
  unfold reflectPair symPair
  rw [turn_add,smul_comm,smul_add]
  exact (h.one true).half h.two

end Reduction

end Kondo
