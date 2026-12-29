module

public import Kondo.ElimReach
public import Kondo.ElimTriangle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}

/-- First component records insertions in other observables. The second
component records the ordered fermion fields. -/
abbrev Key (I M : Type) := List M × List I
abbrev Poly (I M : Type) := Key I M →₀ ℝ
abbrev Input (I M : Type) := Key I M → List I → ℝ

def unitCost (q p : ℝ) (k : Key I M) := q^k.1.length*p^k.2.length

def legCost (q p : ℝ) (f : I → ℝ) (k : Key I M) :=
  unitCost q p k * (1 + reach f k.2)

def nextKey (u v : Key I M) : Key I M := (u.1++v.1,u.2++v.2)
def tailKey (i : I) (u : Key I M) : Key I M := (u.1,i::u.2)
def markKey (v u : Key I M) : Key I M := (v.1++u.1,u.2)

def layerTest (J : Poly I M) (G : Input I M) (u : Key I M) : List I → ℝ :=
  ∑ k ∈ J.support, J k • (fun A => G (markKey k u) (k.2++A))

def tailTest [Fintype I] (U : I → I → ℝ) (G : Input I M) (u : Key I M) (i : I) :
    List I → ℝ :=
  ∑ j, ((-1:ℝ)^u.2.length * U i j) • G (tailKey j u)

/-- A high-frequency equation at one scale. The sign is for low
spectators on the left of the high fields. -/
structure Step [Fintype I] [Fintype M] (C U : I → I → ℝ) (J : I → Poly I M)
    (G : Input I M) : Prop where
  skew : ∀ u, Skew (G u)
  finite : ∀ u A, G u A ≠ 0 →
    u.1.length ≤ Fintype.card M ∧ u.2.length ≤ Fintype.card I
  root : ∀ u i, remainder C (G u) i =
    tailTest U G u i + layerTest (J i) G u

variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}

theorem unitCost_pos (hq : 0 < q) (hp : 0 < p) (l : Key I M) :
    0 < unitCost q p l := by unfold unitCost;positivity

theorem legCost_pos (hq : 0 < q) (hp : 0 < p) (f : I → ℝ) (l : Key I M) :
    0 < legCost q p f l := mul_pos (unitCost_pos hq hp l)
      (add_pos_of_pos_of_nonneg zero_lt_one (reach_nn _ _))

theorem cost_next (q p : ℝ) (u v : Key I M) :
    unitCost q p (nextKey u v) = unitCost q p u * unitCost q p v := by
  simp only [unitCost,nextKey,List.length_append,pow_add]
  ring

theorem cost_tail (q p : ℝ) (u : Key I M) (i : I) :
    unitCost q p (tailKey i u) = p*unitCost q p u := by
  simp only [unitCost,tailKey,List.length_cons,pow_succ]
  ring

theorem cost_mark (q p : ℝ) (u v : Key I M) :
    unitCost q p (markKey u v) = q^u.1.length*unitCost q p v := by
  simp only [unitCost,markKey,List.length_append,pow_add,mul_assoc]

end Reduction

end Kondo
