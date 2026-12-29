module

public import Kondo.ChronoRead

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

open Event

variable {l : List (Event X V)} {ω : Op V →ₗ[ℝ] ℝ}
  {C : Gas.Field X → Gas.Field X → ℝ}

theorem emits (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (ha : ∀ p ∈ l, admissible p)
    (hz : (places l).Pairwise (earlier π τ)) :
    Emits o J π τ T dt g u (freeGrid π τ E T) l := by
  induction l with
  | nil => exact emits_nil ho hj ht E
  | cons p l ih =>
    have h := ih (fun _ hp => ha _ (List.mem_cons_of_mem _ hp))
    rcases p with i|D|e
    · change (i::places l).Pairwise (earlier π τ) at hz
      exact (h (List.pairwise_cons.mp hz).2).node hz
    · exact (h hz).left (ha _ List.mem_cons_self)
    · change (e.2.1::places l).Pairwise (earlier π τ) at hz
      exact (h (List.pairwise_cons.mp hz).2).leg hz

theorem events (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (ha : ∀ p ∈ l, admissible p)
    (hz : (places l).Pairwise (earlier π τ))
    (hs : Only S) (he : (-1:ℝ)^(inputs l).length = 1) (dt g u : ℝ) :
    let ν := gibbs (kinetic o J) T false
    expand id (slotsOf l) dt g u 0 (markedCov (freeGrid π τ E T) (slotsOf l))
      (observe ν π l S) (inputs l) =
      ν (backwards (action o J π τ dt g u) l * S) := by
  have hx := emits (dt:=dt) (g:=g) (u:=u) ho hj ht E ha hz (W:=[]) hs
    (by constructor <;> simp) (by simpa using he)
  simpa only [rowRead,List.append_nil,evalWord,List.map_nil,Wick.product_nil,one_mul] using hx

end Chrono

end Reduction

end Kondo
